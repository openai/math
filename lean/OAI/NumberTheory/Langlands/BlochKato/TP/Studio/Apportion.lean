module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-!
# Apportion a guard budget by thickness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open scoped NNReal

lemma apportion {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ α β : ℝ≥0, α + β = 1 ∧ (α:ℝ) * (a+b) = a ∧ (β:ℝ) * (a+b) = b := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · exact ⟨1, 0, add_zero _, by simp; linarith, by simp; linarith⟩
  refine ⟨⟨_,div_nonneg ha h.le⟩, ⟨_,div_nonneg hb h.le⟩, NNReal.eq ?_,
    div_mul_cancel₀ _ h.ne', div_mul_cancel₀ _ h.ne'⟩
  change a / _ + b / _ = 1
  rw [← add_div, div_self h.ne']

variable {K : Type*} [Group K] [TopologicalSpace K]
  {e : Seam K} {l h a b : ℝ}

lemma Seam.Sash.boost (he : e.Sash l h a) (hb : 0 ≤ b) :
    ((b/a) • e).Sash l h b := by
  refine (he.smul (div_nonneg hb he.thick)).mono ?_
  rcases he.thick.eq_or_lt with rfl|ha
  · simpa using hb
  · exact (div_mul_cancel₀ _ ha.ne').le

lemma Seam.Sash.apportion (he : e.Sash l h a) {α : ℝ≥0} (hα : (α:ℝ) * b = a) :
    (α:ℝ) • (b/a) • e = e := by
  rw [smul_smul, ← mul_div_assoc, hα]
  rcases he.thick.eq_or_lt with rfl|ha
  · have : e = 0 := by ext z; exact le_antisymm (he.le z) (he.nonneg z)
    rw [this, smul_zero]
  · rw [div_self ha.ne', one_smul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
