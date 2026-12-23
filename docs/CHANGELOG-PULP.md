# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](http://keepachangelog.com/en/1.0.0/) and this project adheres to [Semantic Versioning](http://semver.org/spec/v2.0.0.html).

In this sense, we interpret the "Public API" of a hardware module as its port/parameter list.
Versions of the IP in the same major relase are "pin-compatible" with each other. Minor relases are permitted to add new parameters as long as their default bindings ensure backwards compatibility.

## [pulp-v0.4.0] - 2026-12-23

### Added
- Add MX conversion operations to the `CONV` opgroup: `M2F`/`F2M` (MX FP <-> FP with a shared E8M0 scale), `MI2F`/`F2MI` (MX INT8 <-> FP), `MXSCALE`/`MXISCALE` (E8M0 scale computation) and `FNF` (FP -> FP conversion between formats whose widths are not a power-of-two multiple apart)
- Add slot insert mechanism to `fpnew_opgroup_multifmt_slice`: the converted group of a `CONV` insert operation is written into a slot of the target operand (`operands_i[1]`), the slot being selected by `operands_i[2][11:8]`
- Add `EnableSlotSelect` and `EnableMXConv` fields to `fpu_features_t` to enable the slot insert mechanism and the MX conversion datapath
- `MINMAX` with `op_mod_i` set compares and returns the magnitudes of `op[0]` and `op[1]` (absolute minimum / maximum); `op_mod_i` was previously ignored by `MINMAX`
- Add non-saturating (non-sat) mode to `F2M`, selected through `op_mod_i`: `0` saturates; `1` produces signed Inf for E5M2 overflow and canonical NaN for E4M3 overflow. Formats without these encodings remain clamped.
- Add `LaneWidth` and `VectorSize` parameters to `fpnew_mxdotp_multi` and a `VectorSize` parameter to `fpnew_mxdotp_multi_wrapper` (defaults 64 and 8, the previous fixed values); the FP6/FP4 vector sizes are derived from `VectorSize`

### Changed
- **Breaking**: `fpu_features_t` gains the `EnableSlotSelect` and `EnableMXConv` fields; existing feature literals must add both (set them to `1'b0` to keep the previous behaviour)
- `fpnew_cast_multi` takes three operands (`operands_i[0]` source, `[1]` insert target, `[2]` MX scale) and gains the `MxFpFmtConfig`, `MxIntFmtConfig` and `EnableMXScale` parameters
- `fpnew_classifier` replaces the `MX` parameter with a runtime `src_is_mx` input; FP6, FP6ALT and FP4 are always classified as finite-only (they have no Inf/NaN encodings)
- `FNF` between two MX-only formats (FP6, FP6ALT, FP4 on both sides) requires both formats in `FpFmtMask`; every other MX conversion only needs them in `MxFpFmtMask` (the `CONV` opgroup block routes the MX element formats to its merged slice). The predefined `RV64D_Xsflt` keeps them out of `FpFmtMask`, so `NumLanes` and `simd_mask_i` are unchanged
- `DEFAULT_SNITCH_PIPE` is now specified per format: FP6, FP6ALT and FP4 are enabled for `CONV` only and `DISABLED` elsewhere, `ADDMUL` is `MERGED` for FP32/FP64/FP16/FP16ALT only (no FP8/FP8ALT FMA), `DIVSQRT` is `MERGED` for FP32/FP16/FP16ALT only, and the pipeline depths are ADDMUL 2 (FP32/FP64) / 1 (FP16/FP16ALT), DIVSQRT 1, NONCOMP 0, CONV 2, DOTP 3, MXDOTP 3
- Merged opgroup slices only build lanes for formats whose unit type is `MERGED` for that opgroup
- `F2M` with `op_mod_i=0` saturates to the largest finite value for every element format, including FP8 (E5M2), which previously overflowed to infinity; `op_mod_i=1` selects the non-saturating (NONSAT) mode (`docs/README.md`)
- F2M status policy: finite overflow reports OF|NX in both SAT and NONSAT modes. SAT clamps ±Inf inputs and reports OF|NX; NONSAT preserves exact E5M2 infinities without OF/NX. E4M3 overflow maps to canonical NaN without adding NV
- `fpnew_mxdotp_multi_pkg` no longer defines `VectorSize`, `NUM_OPERANDS` or the widths derived from them; they are computed per module from the `VectorSize` parameter
- Restructure the `fpnew_mxdotp_multi` datapath around narrower pipeline cuts (shift amounts computed in stage 1, sum-of-products fused with the accumulator add, windowed normalisation shifter with a radix-4 leading-zero counter) and remove the submodules it supersedes

### Fixed
- Fix upper-half operand selection of vectorial F2F up-casts in `fpnew_opgroup_multifmt_slice` (`MAX_FP_WIDTH/2` -> `Width/2`)
- Fix float-to-integer conversions in fpnew_cast_multi by correcting overflow detection for INT_MIN, applying sign-extension after rounding, and detecting invalid negative-to-unsigned conversions that wrap around to zero.
- Keep infinities exact (no NX, no largest-finite result) in FP-to-FP conversions of `fpnew_cast_multi` (`F2F`, `CPKAB`, `CPKCD`, `FNF`, `M2F`)
- Restrict vectorial cast results and exception flags to participating lanes while retaining the two-operand CPK path.
- Fix I2F overflow to raise `OF` and `NX` instead of `NV`, and ignore floating-point infinity classification for integer inputs.
- Suppress `UF` when a floating-point conversion overflows and saturates.
- Raise `OF` and `NX` when `F2M` saturates an infinite input, including for FP8 (E5M2).
- Raise `NV` for NaN inputs or scales when the `F2M` destination cannot encode NaN.
- Ignore floating-point signalling-NaN classification of integer operands in `MI2F`.
- Raise `OF` and `NX` for `F2MI` saturation; retain `NV` for invalid inputs.
- Compute `MXSCALE` and `MXISCALE` flags from the E8M0 scale exponent and source classification, and pipeline them with the scale result.
- Detect `UF` at the subnormal-to-normal rounding boundary for floating-point cast destinations with infinity support, following OpenHW CVFPU PR #168.
- Fix the `fpnew_mxdotp_multi` "accumulator dominates" result: round it in RTZ/RDN/RUP/ROD, give a zero accumulator the sign of a nonzero SoP, and raise UF when the result is tiny and inexact
- Guard the FP6/FP4 vector slices of `fpnew_mxdotp_multi` against zero-width ranges
- `fpnew_pace_fma_multi`: a non-PACE operation held off at the input while a PACE operation is in flight no longer enters the FMA

## [pulp-v0.3.0] - 2026-07-20

### Added
- Add FP6(E3M2), FP6ALT(E2M3), and FP4(E2M1) floating-point formats
- Add MXDOTP Microscaling dot product multi-format operation group
  - Supports source formats: FP8, FP8ALT, FP6, FP6ALT, FP4, INT8
  - Supports destination formats: FP32, FP16ALT
  - Scaled dot-product and accumulation support with two 8-bit exponent scale factors
- Add PACE (Polynomial Approximation Compute Engine) support in the `ADDMUL` group
  - Evaluates transcendental functions (reciprocal, square root, reciprocal square root) via piecewise polynomial approximation using Horner's method on the FMA unit
  - Requires `ADDMUL` to use the `MERGED` unit type
  - Configurable degree, number of intervals, and target FP formats via `pace_features_t` in `fpu_features_t`
  - Runtime control through new top-level ports `pace_param_i` (packed coefficient/bound bus) and `pace_mode_i`
  - `DEFAULT_PACE_FEATURES` provided as a reference configuration (degree-2, 16 intervals, FP32/FP16/FP16ALT)

### Changed
- Extend classifier to support MX-specific special cases for FP6, FP6ALT, FP4 formats
- Increase number of supported FP formats from 6 to 9
- Increase number of opgroups from 5 to 6
- `fpu_features_t` extended with `MxFpFmtMask`, `MxIntFmtMask`, and `PaceFeatures` fields
- **Breaking**: `fpnew_top` gains two mandatory input ports, `pace_param_i` and `pace_mode_i`; existing integrations must connect them. Tie both to `'0` when PACE is unused (a zeroed `pace_mode_t` clears the `enable` bit).

### Notes
- MXDOTP implementation tested with all element formats enabled, but not yet exhaustively tested with all possible combinations of enabled formats.
- Known limitations documented in TODO comments (see source files for details)

## [pulp-v0.2.3] - 2024-09-27

### Fix
- Fix illegal Verilog `'0`

## [pulp-v0.2.2] - 2024-06-24

### Added
- Add FP16ALT support to THMULTI DivSqrt

## [pulp-v0.2.1] - 2024-06-07

### Fix
- Fix synchronization of THMULTI DivSqrt lanes when FP16ALT, FP8, or FP8ALT are enabled.

## [pulp-v0.2.0] - 2024-05-29

### Added
- Add support for alternative multi-format DivSqrt unit (from openC910), supporting FP64, FP32, FP16 and SIMD operations
- Replace `PulpDivsqrt` top-level parameter with `DivSqrtSel` to choose among the legacy PULP DivSqrt unit (`PULP`), the openE906 DivSqrt (`TH32`), and the openC910 DivSqrt (`THMULTI`). The default choice is set to `THMULTI`

## [pulp-v0.1.3] - 2023-07-19

### Fixed
- Fix `lane_valid` generation for SIMD CAST involving the largest precision available
- Tie some potentially unused (depending on the FPU configuration) bits in `opgroup_multifmt_slice` to zero

## [pulp-v0.1.2] - 2023-06-12

### Fixed
- Fix synchronization scheme for SIMD DivSqrt

## [pulp-v0.1.1] - 2023-05-05

### Fixed
- Fix various tool compatibility issues

## [pulp-v0.1.0] - 2023-05-04

### Added
- Add low and mixed-precision SDOTP with support for stochastic rounding
- Add `FP8alt (1,4,3)` format
- Add support for compressed vector compare results (one bit per comparison in the LSBs)
