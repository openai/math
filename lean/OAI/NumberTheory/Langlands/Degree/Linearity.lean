module

public import OAI.NumberTheory.Langlands.Degree.RegularCut
public import OAI.NumberTheory.Langlands.DegreeAlgebra

/-!
# Linearity of restricting degrees
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Degree

open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable (D E : Degree L) {x y : L}

lemma slice'_add (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥)
    (kx : E x ≠ ⊥) (ky : E y ≠ ⊥) :
    (D + E).slice' h = D.slice' h + E.slice' h := by
  ext z
  rw [(D + E).slice'_apply (EReal.add_ne_bot_iff.mpr ⟨hx,kx⟩)
      (EReal.add_ne_bot_iff.mpr ⟨hy,ky⟩),
    add_apply, add_apply, add_apply, D.slice'_apply hx hy, E.slice'_apply kx ky]
  simp only [sub_eq_add_neg, EReal.neg_add (.inl hx) (.inr kx)]
  ac_rfl

lemma smul_finite (hx : D x ≠ ⊥) (a : ℝ≥0) : (a • D) x ≠ ⊥ := by
  rw [smul_apply, ← EReal.coe_toReal (D.ne_top _) hx, ← EReal.coe_mul]
  exact EReal.coe_ne_bot _

lemma slice'_smul (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) (a : ℝ≥0) :
    (a • D).slice' h = a • D.slice' h := by
  ext z
  rw [(a • D).slice'_apply (D.smul_finite hx _) (D.smul_finite hy _),
    smul_apply, smul_apply, smul_apply, D.slice'_apply hx hy,
    EReal.mul_sub_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _)]

