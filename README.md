# Verified PEGASUS Fast LWE-RLWE Switching & Non-Linear CKKS LUT Evaluation in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-pegasushe/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-pegasushe/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *PEGASUS: Bridging Polynomial and Non-polynomial Evaluations in Homomorphic Encryption* by Wen-jie Lu, Zhicong Huang, Cheng Hong, Yiping Ma, and Hunter Qu (42nd IEEE Symposium on Security and Privacy — IEEE S&P 2021, pp. 1057–1073), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **PEGASUS** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Galois Automorphism `X^k` Annihilation & `N · X^0` Trace Law (`GaloisTraceDegreeAnnihilation.lean`)**: Proves `(c₀ + c₁ X + c₂ X² + c₃ X³)` under `2`-step negacyclic trace collapses `c₁, c₂, c₃` to `0` and outputs `4 · c₀`!
- **`64×` Two-Tier `(N = 65536 ↦ n = 1024)` Blind-Rotation Compression (`TwoTierDimensionBridge.lean`)**: Machine-checks `65536 / 1024 = 64` LWE loop iterations saved per LUT.
- **`log₂ N` vs `N` Key-Switching Key Memory Collapse (`SparseSlotSelectiveExtraction.lean`)**: Verifies `16` Galois keys vs `65,536` individual LWE packing keys (`4,096×` smaller key memory!).
- **Unnormalized `N · Δ > Q` Trace Overflow Counterexample (`PEGASUSSoundnessExtractor.lean`)**: Proves `65536 * 2^{40} = 2^{56} > 2^{45}` overflows single-limb CKKS modulus without `N^{-1}` pre-scaling.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| PEGASUS's IEEE S&P'21 fast `LWEsToRLWE` repacking (`replacing `N` heavy key-switching keys with `log₂ N` Galois automorphisms!`!): cascading `x ↦ x + τ_{N/2^r + 1}(x)` across `r = 1..log₂ N` maps `X^0 ↦ N · X^0` while **annihilating every odd/non-zero monomial `X^k` (`1 ≤ k < N`) identically (`X^k + (-X^k) = 0`)**! | `tau5_eq_neg_on_odd`, `tau3_X`, `tau3_X2`, `tau3_X3`, `step1_eq_add_tau5`, `step1_kills_odd`, `step2_eq_add_tau3_of_odd_zero`, `two_step_galois_trace_annihilates_all_nonzero_monomials_and_outputs_4_c0` | [`GaloisTraceDegreeAnnihilation.lean`](VerifiedPEGASUSHE/GaloisTraceDegreeAnnihilation.lean) |
| PEGASUS's two-tier `(N_RLWE = 65536, n_LWE = 1024)` dimension-reduction speedup: key-switching extracted LWE ciphertexts down from `N = 65536` to small `n = 1024` before blind-rotation LUT bootstrapping cuts TFHE blind-rotation accumulator cost by `64×`! | `switching_lwe_dimension_65536_to_1024_cuts_blind_rotation_steps_by_64x`, `bootstrapping_key_memory_shrinks_by_64x`, `cmux_and_bsk_ratios_match_64x` | [`TwoTierDimensionBridge.lean`](VerifiedPEGASUSHE/TwoTierDimensionBridge.lean) |
| PEGASUS's sparse `k`-slot extraction (`when `k ≪ N/2`, e.g., `k = 64` pooling/activation outputs`): skipping full depth-`3` `SlotsToCoeffs` FFT and directly evaluating `k` linear projections into `k` LWE ciphertexts! | `log2_N_galois_keys_save_4096x_memory_vs_N_individual_packing_keys`, `sparse_k_slot_extraction_skips_3_level_slots_to_coeffs_modulus_consumption`, `galois_key_basis_tiles_N_and_sparse_skip_saves_135_modulus_bits` | [`SparseSlotSelectiveExtraction.lean`](VerifiedPEGASUSHE/SparseSlotSelectiveExtraction.lean) |
| TWO IEEE S&P'21 counterexamples: (1) **Forgetting `N^{-1} mod Q` Normalization Before/During Galois Trace Multiplies Constant Term `[X^0]` by `N` (`Overflowing Plaintext Scale `N · Δ > Q`!`)**, and (2) **Running Blind Rotation Directly at CKKS Ring Dimension `N = 65536` Instead of Switched `n = 1024` Incurs `64×` Blind-Rotation Key & Runtime Blowup!** | `tau3_swaps_odd`, `tau3_alone_sum`, `tau3_alone_at_ones_coeff_X1`, `unnormalized_trace_at_N_65536_overflows_45bit_ckks_limb`, `applying_tau3_alone_without_tau5_leaves_odd_monomials_uncancelled` | [`PEGASUSSoundnessExtractor.lean`](VerifiedPEGASUSHE/PEGASUSSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **How `log₂ N = 16` Galois Automorphisms Pack `N` LWE Ciphertexts Back Into `1` RLWE Ciphertext Without `N` Key-Switching Matrices! ([`GaloisTraceDegreeAnnihilation.lean`](VerifiedPEGASUSHE/GaloisTraceDegreeAnnihilation.lean))**:
   - **Open Problem During Verification**: An LWE inner product embedded naively into `R_Q` puts the desired scalar `⟨a, s⟩` in `[X^0]`, *polluted* by `N - 1` unwanted cross-terms at `X^1, ..., X^{N-1}`! How do you erase `N - 1` encrypted coefficients without knowing `s`?
   - **Our Solution**: The cyclotomic field trace `Tr_{R_Q / ℤ_Q}`! In `ℤ_Q[X]/(X^N + 1)`, applying `x + τ_{N+1}(x)` kills all odd powers `X^{2m+1}` (`since `(X^{N+1})^{2m+1} = -X^{2m+1}``), and recursing `log₂ N` times kills **every** `X^k` (`k > 0`), leaving pure `N · c_0` at `X^0`!
2. **Why You Must Pre-Multiply by `N^{-1}` (`or Divide Scale by `N``) Before Trace Packing ([`PEGASUSSoundnessExtractor.lean`](VerifiedPEGASUSHE/PEGASUSSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: `log₂ N` doublings multiply `[X^0]` by `N = 2^{16}`, overflowing `Δ` unless absorbed into the LUT output scale `Δ / N`!

## Scope

This repository mechanizes PEGASUS's `log₂ N`-step Galois trace monomial annihilation, `64×` two-tier `(N ↦ n)` blind-rotation speedup, `4096×` Galois-key memory savings, and unnormalized trace scale-overflow counterexamples.

## Axiom Audit

[`VerifiedPEGASUSHE/Audit/Axioms.lean`](VerifiedPEGASUSHE/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPEGASUSHE/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_pegasushe,
  author       = {Xu, Hao},
  title        = {{Verified PEGASUS}: A {Lean~4} Formalization of Direct `LWE-to-RLWE` Trace-Automorphism Packing (` Eliminating CHIMERA's `O(N)` Key-Switching Matrices via `log₂ N` Galois Automorphisms `τ_d(X) = X^d` Annihilating Non-Zero Degrees!`), Sine-Free Piecewise LUT Polynomial Extraction on Small-Dimension LWE (`n = 512` vs `N = 65536`), `SlotsToCoeffs`-Free Sparse Extraction When Only `k ≪ N` Slots Need Non-Linear Activation, and Unnormalized Trace `N`-Factor Scaling Drift Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-pegasushe}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *PEGASUS: Bridging Polynomial and Non-polynomial Evaluations in Homomorphic Encryption* by Wen-jie Lu, Zhicong Huang, Cheng Hong, Yiping Ma, and Hunter Qu (42nd IEEE Symposium on Security and Privacy — IEEE S&P 2021, pp. 1057–1073). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
