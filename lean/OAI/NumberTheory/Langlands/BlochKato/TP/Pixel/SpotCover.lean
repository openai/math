module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Cover
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgePulse

/-!
# Pixel: anchor cover

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Light Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


open TimeGroup

lemma covered_anchor {F : Profile K} {a b : Anchor K}
    (g : Gentle F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ z x, 0 < F z → 0 < a x →
      2 * (scale z * max (F z) (a x)) ≤ b (z⁻¹ * x)) :
    Covered F (Pole.anchor a) (Pole.anchor b) := by
  have m : MaxCover ((2 : ℝ≥0) • F.dual) ((2 : ℝ≥0) • a : Anchor K) b := by
    intro u x
    obtain ⟨z,rfl⟩ := inv_surjective u
    change 0 < 2 * F.dual z⁻¹ → 0 < 2 * a x →
      max (2 * F.dual z⁻¹) (2 * a x / scale z⁻¹) ≤ b _
    rw [Profile.dual_apply_inv, scale_inv, div_inv_eq_mul, mul_assoc, mul_comm (a x)]
    intro f p
    simpa [mul_max_of_nonneg _ _ (scale_pos z).le,
      mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num)] using h z x
      (pos_of_mul_pos_right (pos_of_mul_pos_right f (by norm_num)) (scale_pos z).le)
      (pos_of_mul_pos_right p (by norm_num))
  intro R
  obtain ⟨_,c⟩ := (g.dual.smul 2).exists_rated R
  have w := Rates.pulse_flip (Rates.pulse_anchor
    (show (1/2 : ℝ≥0) + 1/2 = 1 by norm_num)
    (smul_nonneg (by norm_num) ha) hb m c le_rfl)
  rw [smul_smul,smul_smul] at w
  norm_num at w
  exact ⟨_,w⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
