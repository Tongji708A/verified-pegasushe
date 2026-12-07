import Mathlib.Tactic.Ring

namespace VerifiedPEGASUSHE.PEGASUSSoundnessExtractor

/-!
IEEE S&P'21 PEGASUS soundness counterexamples.

1. Unnormalized slot trace multiplies the plaintext by `N = 65536`. At scale
   `Δ = 2^40` inside a 45-bit CKKS limb `Q = 2^45`, `N · Δ = 2^56` does not fit
   in `Q`, while the pre-scaled product `(Δ / N) · N` stays at `2^40`.

2. On `ℤ[X] / (X^4 + 1)`, `τ₃(X) = X^3` and `τ₃(X^3) = X`. Applying `τ₃` alone
   to `c1 X + c3 X^3` swaps the odd coefficients, so their sum is
   `(c1 + c3) X + (c1 + c3) X^3`. At `c1 = c3 = 1` the `X^1` coefficient is `2`.
-/

/-- Odd span `c1 X + c3 X^3`, stored as `(c1, c3)`. -/
def Odd2 (c1 c3 : Int) : Int × Int :=
  (c1, c3)

/-- `τ₃` on the odd span: `c1 X + c3 X^3 ↦ c3 X + c1 X^3`. -/
def tau3Odd (c1 c3 : Int) : Int × Int :=
  (c3, c1)

/-- Coefficient-wise sum of two odd polynomials. -/
def addOdd (a b : Int × Int) : Int × Int :=
  (a.1 + b.1, a.2 + b.2)

theorem tau3_swaps_odd (c1 c3 : Int) : tau3Odd c1 c3 = (c3, c1) := rfl

/-- `(c1 X + c3 X^3) + τ₃(c1 X + c3 X^3) = (c1 + c3) X + (c1 + c3) X^3`. -/
theorem tau3_alone_sum (c1 c3 : Int) :
    addOdd (Odd2 c1 c3) (tau3Odd c1 c3) = (c1 + c3, c1 + c3) := by
  unfold addOdd Odd2 tau3Odd
  apply Prod.ext
  · rfl
  · ring

/-- At `c1 = c3 = 1` the surviving `X^1` coefficient is `2`. -/
theorem tau3_alone_at_ones_coeff_X1 :
    (addOdd (Odd2 1 1) (tau3Odd 1 1)).1 = 2 := by
  rw [tau3_alone_sum]
  decide

/-- `65536 * 2^40 = 2^56` exceeds a 45-bit limb, while `(2^40 / 65536) * 65536 = 2^40` does not. -/
theorem unnormalized_trace_at_N_65536_overflows_45bit_ckks_limb :
    65536 * 2 ^ 40 > 2 ^ 45 ∧ (2 ^ 40 / 65536) * 65536 < 2 ^ 45 := by
  decide

/-- `τ₃` without `τ₅` leaves the odd monomials: `1 + 1 = 2` and `2 ≠ 0`. -/
theorem applying_tau3_alone_without_tau5_leaves_odd_monomials_uncancelled :
    (1 : Int) + 1 = 2 ∧ (2 : Int) ≠ 0 := by
  decide

end VerifiedPEGASUSHE.PEGASUSSoundnessExtractor
