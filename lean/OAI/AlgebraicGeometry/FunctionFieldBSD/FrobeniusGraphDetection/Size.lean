module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Tail
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Dimension

/-!
# Normalizing dimensions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}


/-- Normalization by the product of ranks (for `r` slots). -/
def ratio (ι : Type) [Fintype ι] (r : ℕ) : ℕ →+ ℝ where
  toFun n := (n : ℝ) / (Fintype.card ι : ℝ)^r
  map_zero' := by simp
  map_add' _ _ := by simp [add_div]

variable [Fintype ι] {ι' : Type} [Fintype ι'] {r : ℕ}

lemma ratio_apply (n : ℕ) : ratio ι r n = (n : ℝ) / (Fintype.card ι : ℝ)^r := rfl

lemma ratio_mono : Monotone (ratio ι r) := by
  intro x y h
  simp only [ratio_apply]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (pow_nonneg (Nat.cast_nonneg _) _)

lemma ratio_mul (r r' a b : ℕ) :
    ratio ι (r+r') (a*b) = ratio ι r a * ratio ι r' b := by
  simp [ratio_apply, pow_add, div_mul_div_comm]

variable [Nonempty ι] [Nonempty ι']

lemma ratio_le {a b : ℕ} :
    ratio ι r a ≤ ratio ι' r b ↔
      a * Fintype.card ι' ^ r ≤ b * Fintype.card ι ^ r := by
  rw [ratio_apply, ratio_apply, div_le_div_iff₀
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)]
  exact_mod_cast Iff.rfl

lemma ratio_mul_card (n : ℕ) : ratio ι r (Fintype.card ι ^ r * n) = n := by
  rw [ratio_apply, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ (ne_of_gt
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _))]

variable [FiniteDimensional k C]

lemma ratio_corner :
    ratio ι 1 (finrank k (ι → C)) = finrank k C := by
  simpa [finrank_pi_fintype] using ratio_mul_card (ι := ι) (r := 1) (finrank k C)

lemma ratio_U : ratio ι (q+1) (finrank k (U k C q ι)) = (finrank k C : ℝ)^(q+1) := by
  rw [finrank_U, mul_pow, ratio_mul_card, Nat.cast_pow]

namespace Stage

variable (s : Stage k C q)

lemma ratio_fil (n) :
    ratio ι 1 (finrank k (s.fil (ι := ι) n)) = finrank k ((s.J^n).restrictScalars k) := by
  rw [fil, finrank_pi_space]
  simpa using
    ratio_mul_card (ι := ι) (r := 1) (finrank k ((s.J^n).restrictScalars k))

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
