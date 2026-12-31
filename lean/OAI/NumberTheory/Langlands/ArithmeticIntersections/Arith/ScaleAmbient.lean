module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Ambient tilt under scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac NNReal
open MeasureTheory

variable {R : Arith} (c : {x : ℝ // 0 < x})
variable {L : Type*} [CompleteLattice L]

section Scores

variable [Ranked L] [CutOK L]

private theorem scale_exists_degree {F : Score L}
    (h : ∃ D : Degree L, ∀ x, D x = ↑(F.pair (.ind x))) :
    ∃ D : Degree L, ∀ x, D x = ↑((F.scale c).pair (.ind x)) := by
  obtain ⟨D, h⟩ := h
  refine ⟨scaleNN c • D, fun x => ?_⟩
  rw [Degree.smul_apply, h, Score.scale_pair _ _ c.property.le, EReal.coe_mul]
  rfl

theorem scale_score_degree (F : Score L) :
    (F.scale c).degree = scaleNN c • F.degree := by
  classical
  by_cases h : ∃ D : Degree L, ∀ x, D x = ↑(F.pair (.ind x))
  · refine Degree.ext fun x => ?_
    rw [Score.degree_apply_of_exists (scale_exists_degree c h), Degree.smul_apply,
      Score.degree_apply_of_exists h, Score.scale_pair _ _ c.property.le, EReal.coe_mul]
    rfl
  · have k : ¬ ∃ D : Degree L, ∀ x, D x = ↑((F.scale c).pair (.ind x)) := by
      intro k
      have m := scale_exists_degree (c⁻¹) k
      change ∃ D : Degree L, ∀ x, D x = ↑(((F.scale c).scale (c : ℝ)⁻¹).pair (.ind x)) at m
      rw [Score.scale_scale _ c.property.le (inv_nonneg.mpr c.property.le),
        inv_mul_cancel₀ c.property.ne', Score.scale_one] at m
      contradiction
    rw [Score.degree, Score.degree, dite_eq_right k, dite_eq_right h, smul_zero]

theorem scale_score_sum (fs : List (Score L)) :
    (fs.map Score.degree).sum =
      scaleNN c • ((fs.map (·.scale (c : ℝ)⁻¹)).map Score.degree).sum := by
  induction fs with
  | nil => simp
  | cons F fs h =>
    simp only [List.map_cons, List.sum_cons, smul_add]
    rw [h, ← scale_score_degree c, Score.scale_scale _ (inv_nonneg.mpr c.property.le) c.property.le,
      mul_inv_cancel₀ c.property.ne', Score.scale_one]

end Scores

theorem scale_finiteStep (F : Score L) (h : F.FiniteStep) :
    (F.scale c).FiniteStep := by
  refine Set.Finite.subset h ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (Score.ge_scale _ c.property _).symm⟩

section Tilt

variable [Coherent R] {P Q : R.G}

theorem TensorScore.scale {F : Score (Sb P)} {G : Score (Sb Q)} {H}
    (h : TensorScore F G H) :
    TensorScore (F.scale c) (G.scale c) (H.scale c) := by
  intro t
  rw [Score.gt_scale _ c.property, h]
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun e =>
      le_iSup_of_le (a*c) (le_iSup_of_le (b*c) (le_iSup_of_le
        (by rw [← add_mul]; exact (div_lt_iff₀ c.property).mp e) ?_))
    simp [Score.ge_scale _ c.property, c.property.ne']
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun e =>
      le_iSup_of_le (a/c) (le_iSup_of_le (b/c) (le_iSup_of_le
        (by rw [← add_div]; exact div_lt_div_of_pos_right e c.property) ?_))
    simp [Score.ge_scale _ c.property]

theorem TensorList.unscale {P Q : (R.scale c).G}
    {fs : List (Score (Sb P))} {gs : List (Score (Sb Q))} {hs}
    (h : TensorList (R := R.scale c) (P := P) (Q := Q) fs gs hs) :
    TensorList (R := R) (P := P) (Q := Q) (fs.map (·.scale (c : ℝ)⁻¹))
      (gs.map (·.scale (c : ℝ)⁻¹)) (hs.map (·.scale (c : ℝ)⁻¹)) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.scale (c⁻¹)) ih

theorem Bundle.scale_tilt (A : R.Bundle) (fs : List (Score A.Cut)) :
    (A.scale c).tilt fs = scaleNN c • A.tilt (fs.map (·.scale (c : ℝ)⁻¹)) := by
  erw [Bundle.tilt, Bundle.tilt, smul_add, Bundle.scale_degree]
  congr 1
  exact scale_score_sum c fs

theorem Bundle.scale_tilt_law (A : R.Bundle) (fs : List (Score A.Cut)) :
    ((A.scale c).tilt fs).hn.law =
      (A.tilt (fs.map (·.scale (c : ℝ)⁻¹))).hn.law.map ((c : ℝ) * ·) := by
  rw [Bundle.scale_tilt]
  change (scaleNN c • A.tilt _).hn.law = _
  rw [Degree.hn_smul]
  exact scale_law ..

end Tilt

instance [Ambient R] : Ambient (R.scale c) where
  tiltConvolution A B fs gs hs h hf hg := by
    cases A using Bundle.scale_induct
    cases B using Bundle.scale_induct
    rename_i A B
    erw [Bundle.scale_tilt_law c (A.tensor B) hs, Bundle.scale_tilt_law c A fs,
      Bundle.scale_tilt_law c B gs, Ambient.tiltConvolution A B (TensorList.unscale c h),
      scale_conv]
    · rfl
    · intro F hF
      obtain ⟨f, h', rfl⟩ := List.mem_map.mp hF
      exact scale_finiteStep (c⁻¹) _ (hf f h')
    · intro G hG
      obtain ⟨g, h', rfl⟩ := List.mem_map.mp hG
      exact scale_finiteStep (c⁻¹) _ (hg g h')

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
