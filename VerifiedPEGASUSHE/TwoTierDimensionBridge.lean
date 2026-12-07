namespace VerifiedPEGASUSHE.TwoTierDimensionBridge

/-!
PEGASUS two-tier dimension bridge.

TFHE blind rotation performs one external product (`CMux`) for each LWE secret
coordinate. Dropping the LWE dimension from the RLWE ring degree
`N = 65536` to `n = 1024` therefore cuts both the blind-rotation step count
and the bootstrapping-key length by `65536 / 1024 = 64`.
-/

/-- RLWE ring degree used as the large LWE dimension before key switching. -/
def N_RLWE : Nat := 65536

/-- Target LWE dimension after the two-tier switch. -/
def n_LWE : Nat := 1024

/-- External products (`CMux`) executed per LWE secret coordinate. -/
def cmuxPerSecretCoordinate : Nat := 1

/-- Decomposition digits stored per bootstrapping-key entry (both tiers). -/
def bskDigits : Nat := 64

/-- Blind-rotation `CMux` count is one per secret coordinate. -/
def blindRotationCmuxCount (dimension : Nat) : Nat :=
  cmuxPerSecretCoordinate * dimension

theorem switching_lwe_dimension_65536_to_1024_cuts_blind_rotation_steps_by_64x :
    blindRotationCmuxCount N_RLWE = 65536 ∧
    blindRotationCmuxCount n_LWE = 1024 ∧
    N_RLWE / n_LWE = 64 := by
  decide

/-- Bootstrapping-key length scales with dimension times the digit count. -/
def bootstrappingKeyLength (dimension : Nat) : Nat :=
  dimension * bskDigits

theorem bootstrapping_key_memory_shrinks_by_64x :
    bootstrappingKeyLength N_RLWE > bootstrappingKeyLength n_LWE ∧
    N_RLWE / n_LWE = 64 ∧
    65536 * 64 > 1024 * 64 ∧
    (65536 / 1024 = 64) := by
  decide

/-- Both the `CMux` count and the bootstrapping-key length shrink by the same factor. -/
theorem cmux_and_bsk_ratios_match_64x :
    blindRotationCmuxCount N_RLWE / blindRotationCmuxCount n_LWE = 64 ∧
    bootstrappingKeyLength N_RLWE / bootstrappingKeyLength n_LWE = 64 ∧
    blindRotationCmuxCount N_RLWE = N_RLWE ∧
    blindRotationCmuxCount n_LWE = n_LWE := by
  decide

end VerifiedPEGASUSHE.TwoTierDimensionBridge
