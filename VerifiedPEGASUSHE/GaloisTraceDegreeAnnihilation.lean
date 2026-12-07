import Mathlib.Tactic.Ring

namespace VerifiedPEGASUSHE.GaloisTraceDegreeAnnihilation

/-!
`log₂ N`-step Galois automorphism trace on `R[X] / (X^4 + 1)` (`N = 4`).

`X^4 = -1`, so the two automorphisms used by the PEGASUS trace are
`τ₅ : X ↦ X^5 = -X` and `τ₃ : X ↦ X^3`, with
`τ₃(X^2) = X^6 = -X^2` and `τ₃(X^3) = X^9 = X`.
-/

variable {R : Type*} [CommRing R]

/-- Image of `c0 + c1 X + c2 X^2 + c3 X^3` under `τ₅` (`X ↦ -X`). -/
def tau5 (c0 c1 c2 c3 : R) : R × R × R × R :=
  (c0, -c1, c2, -c3)

/-- Image under `τ₃` (`X ↦ X^3`): `(c0, c1, c2, c3) ↦ (c0, c3, -c2, c1)`. -/
def tau3 (d0 d1 d2 d3 : R) : R × R × R × R :=
  (d0, d3, -d2, d1)

/-- Coefficient-wise sum in `R[X] / (X^4 + 1)`. -/
def add4 (a b : R × R × R × R) : R × R × R × R :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

/-- Step 1: `c ↦ c + τ₅(c) = (2 c0, 0, 2 c2, 0)`. -/
def step1 (c0 c1 c2 c3 : R) : R × R × R × R :=
  (c0 + c0, c1 + (-c1), c2 + c2, c3 + (-c3))

/-- Step 2 after the degree is halved: `d ↦ (2 d0, 0, 0, 0)` on the Step-1 image. -/
def step2 (d0 d1 d2 d3 : R) : R × R × R × R :=
  (d0 + d0, d1 + (-d1), d2 + (-d2), d3 + (-d3))

/-- `τ₅` then `τ₃` trace, as a coefficient 4-tuple. -/
def trace4 (c0 c1 c2 c3 : R) : R × R × R × R :=
  let s := step1 c0 c1 c2 c3
  step2 s.1 s.2.1 s.2.2.1 s.2.2.2

def trace4_0 (c0 c1 c2 c3 : R) : R := (trace4 c0 c1 c2 c3).1

def trace4_1 (c0 c1 c2 c3 : R) : R := (trace4 c0 c1 c2 c3).2.1

def trace4_2 (c0 c1 c2 c3 : R) : R := (trace4 c0 c1 c2 c3).2.2.1

def trace4_3 (c0 c1 c2 c3 : R) : R := (trace4 c0 c1 c2 c3).2.2.2

theorem tau5_eq_neg_on_odd (c0 c1 c2 c3 : R) :
    tau5 c0 c1 c2 c3 = (c0, -c1, c2, -c3) := rfl

/-- `τ₃(X) = X^3`. -/
theorem tau3_X : tau3 (0 : R) 1 0 0 = ((0 : R), 0, 0, 1) := by
  simp [tau3]

/-- `τ₃(X^2) = X^6 = -X^2`. -/
theorem tau3_X2 : tau3 (0 : R) 0 1 0 = ((0 : R), 0, -1, 0) := by
  simp [tau3]

/-- `τ₃(X^3) = X^9 = X`. -/
theorem tau3_X3 : tau3 (0 : R) 0 0 1 = ((0 : R), 1, 0, 0) := by
  simp [tau3]

theorem step1_eq_add_tau5 (c0 c1 c2 c3 : R) :
    step1 c0 c1 c2 c3 = add4 (c0, c1, c2, c3) (tau5 c0 c1 c2 c3) := by
  simp [step1, add4, tau5]

/-- After Step 1 the odd monomials are gone: `d = (2 c0, 0, 2 c2, 0)`. -/
theorem step1_kills_odd (c0 c1 c2 c3 : R) :
    step1 c0 c1 c2 c3 = (2 * c0, (0 : R), 2 * c2, (0 : R)) := by
  apply Prod.ext
  · show c0 + c0 = 2 * c0
    ring
  · apply Prod.ext
    · show c1 + -c1 = 0
      ring
    · apply Prod.ext
      · show c2 + c2 = 2 * c2
        ring
      · show c3 + -c3 = 0
        ring

/-- On the Step-1 image, `d1 = d3 = 0`, so `τ₃(d) = (d0, 0, -d2, 0)` and
`step2` is exactly `d + τ₃(d)`. -/
theorem step2_eq_add_tau3_of_odd_zero (d0 d2 : R) :
    step2 d0 (0 : R) d2 (0 : R) =
      add4 (d0, (0 : R), d2, (0 : R)) (tau3 d0 (0 : R) d2 (0 : R)) := by
  simp [step2, add4, tau3]

/-- Two Galois steps annihilate every non-constant monomial and return `4 c0`. -/
theorem two_step_galois_trace_annihilates_all_nonzero_monomials_and_outputs_4_c0
    (c0 c1 c2 c3 : R) :
    (trace4_0 c0 c1 c2 c3, trace4_1 c0 c1 c2 c3, trace4_2 c0 c1 c2 c3,
        trace4_3 c0 c1 c2 c3) =
      (4 * c0, (0 : R), (0 : R), (0 : R)) := by
  have hstep1 : step1 c0 c1 c2 c3 = (2 * c0, (0 : R), 2 * c2, (0 : R)) :=
    step1_kills_odd c0 c1 c2 c3
  have htau3 :
      tau3 (2 * c0) (0 : R) (2 * c2) (0 : R) =
        (2 * c0, (0 : R), -(2 * c2), (0 : R)) := by
    simp [tau3]
  have hfaithful :
      step2 (2 * c0) (0 : R) (2 * c2) (0 : R) =
        add4 (2 * c0, (0 : R), 2 * c2, (0 : R))
          (tau3 (2 * c0) (0 : R) (2 * c2) (0 : R)) :=
    step2_eq_add_tau3_of_odd_zero (2 * c0) (2 * c2)
  -- `d + τ₃(d) = (2 d0, 0, d2 - d2, 0) = (4 c0, 0, 0, 0)`.
  simp only [trace4_0, trace4_1, trace4_2, trace4_3]
  rw [trace4, hstep1, hfaithful, htau3, add4]
  apply Prod.ext
  · show 2 * c0 + 2 * c0 = 4 * c0
    ring
  · apply Prod.ext
    · show (0 : R) + 0 = 0
      ring
    · apply Prod.ext
      · show 2 * c2 + -(2 * c2) = 0
        ring
      · show (0 : R) + 0 = 0
        ring

end VerifiedPEGASUSHE.GaloisTraceDegreeAnnihilation
