module

public import OAI.Geometry.Langlands.EF.FS.FastSum
public import Mathlib.Algebra.Field.Rat

/-!
# A diagonal identity

Part of the Euclidean-flat proof for P1. Pure math.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

theorem cancel {Q A S J : Type} [Finite Q] [Finite A] [Finite S] [Finite J]
    (one : Q) (reg : J → Q) (w : J → ℚ)
    (I : ℚ) (N : Q × A × S → ℚ) (C : Q → A → ℚ) (β : S → ℚ)
    (U : Q → Q × A × S → ℚ)
    (H : A → Q × A × S → ℚ)
    (T : A → Q × A × S → S → ℚ)
    (G : J → Q × A × S → ℚ)
    (unit : ∑ᶠ p, U one p = 1)
    (code : ∀ (q : Q) a τ,
      ∑ᶠ j, w j * U (reg j) (q, a, τ) = C q a * β τ)
    (decomp : ∀ (p : Q × A × S) (κ : Q → ℚ),
      (∑ᶠ q, ∑ᶠ a, H a p * (C q a * κ q)) = I * κ one + ∑ᶠ j, G j p * κ (reg j))
    (con : ∀ (q : Q) a τ, N (q, a, τ) = ∑ᶠ p, T a p τ * U q p) :
    I = (∑ᶠ p, ∑ᶠ q, ∑ᶠ a, (H a p - ∑ᶠ τ, β τ * T a p τ) * (C q a * U q p))
          + ∑ᶠ p, ∑ᶠ j, (w j * N p - G j p) * U (reg j) p := by
  have left :
      (∑ᶠ p, ∑ᶠ q, ∑ᶠ a, H a p * (C q a * U q p)) =
        I + ∑ᶠ p, ∑ᶠ j, G j p * U (reg j) p := by
    rw [finsum_congr (fun p => decomp p (fun q => U q p))]
    rw [FS.sum_add, ← FS.mul_sum, unit, mul_one]
  have cross :
      (∑ᶠ p, ∑ᶠ q, ∑ᶠ a, (∑ᶠ τ, β τ * T a p τ) * (C q a * U q p)) =
        ∑ᶠ p, ∑ᶠ j, w j * N p * U (reg j) p := by
    rw [FS.sum_comm, FS.sum_prod_type (ι := Q)]
    refine finsum_congr fun q => ?_
    rw [FS.sum_comm, FS.sum_prod_type]
    refine finsum_congr fun a => ?_
    simp only [FS.sum_mul]
    rw [FS.sum_comm]
    refine finsum_congr fun τ => ?_
    calc
      _ = C q a * β τ * N (q, a, τ) := by
        rw [con, FS.mul_sum]
        exact finsum_congr fun _ => by ac_rfl
      _ = _ := by
        rw [← code, FS.sum_mul]
        exact finsum_congr fun _ => mul_right_comm ..
  simp only [sub_mul, FS.sum_sub]
  rw [left, cross, ← add_sub_assoc, sub_add_cancel, add_sub_cancel_right]

end OAI.Geometry.Langlands.EF.Glue
