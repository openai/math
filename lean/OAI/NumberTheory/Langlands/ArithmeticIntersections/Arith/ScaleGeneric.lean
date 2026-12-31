module

public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleRow
public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
public import OAI.NumberTheory.Langlands.LMSPull
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Generic LMS under scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith) (c : {x : ℝ // 0 < x}) [LengthComplete R.G]

private lemma bi (A : Row R.B) :
    Function.Bijective (dilate c : R.generic A → R.generic A) := by
  have d := (inv_pos.mpr c.prop).le
  refine Function.bijective_iff_has_inverse.mpr ⟨dilate (c : ℝ)⁻¹, ?_, ?_⟩
  · intro x
    rw [dilate_dilate _ d c.prop.le, inv_mul_cancel₀ c.prop.ne', one_dilate]
  intro x
  rw [dilate_dilate _ c.prop.le d, mul_inv_cancel₀ c.prop.ne', one_dilate]

private lemma mono' (A : Row R.B) (t : ℝ) :
    Monotone (dilate t : R.generic A → R.generic A) := by
  intro x y h
  apply A.toScore.le_iff_le.mp
  rw [Row.toScore_dilate, Row.toScore_dilate, Score2.dilate_eq, Score2.dilate_eq]
  exact Score.scale_mono (F := (A.toScore x).toScore) (G := (A.toScore y).toScore)
    (A.toScore.monotone h) _

private lemma le (A : Row R.B) (x y : R.generic A) :
    dilate c x ≤ dilate c y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => mono' _ _ _ h⟩
  simpa only [dilate_dilate _ (inv_pos.mpr c.prop).le c.prop.le, inv_mul_cancel₀ c.prop.ne',
    one_dilate] using mono' R A (c : ℝ)⁻¹ h

private lemma dil_shift (A : Row R.B) (x : R.generic A) (t : ℝ) :
    dilate c (shift x t) = shift (dilate c x) (c * t) := by
  apply A.toScore.injective
  rw [Row.toScore_dilate, Row.toScore_shift, Row.toScore_shift, Row.toScore_dilate,
    Score2.dilate_eq, Score2.dilate_eq]
  apply Score2.toScore_injective
  ext z : 2
  rw [Score2.toScore_scale, Score.ge_scale _ c.prop, Score2.toScore_addConst,
    Score2.toScore_addConst, Score.ge_addConst, Score.ge_addConst, Score2.toScore_scale,
    Score.ge_scale _ c.prop, sub_div, mul_div_cancel_left₀ _ c.prop.ne']

private lemma dil_rk (A : Row R.B) (x : R.generic A) :
    rk (dilate c x) = c * rk x := by
  apply mul_left_cancel₀ A.dim_ne_zero
  rw [mul_left_comm A.dim (c : ℝ), ← Row.mean_toScore, ← Row.mean_toScore,
    Row.toScore_dilate, Score2.dilate_eq]
  exact Score.mean_scale (A.toScore x).toScore c.prop.le

instance : LengthComplete (R.scale c).G := (inferInstance : LengthComplete R.G)

set_option backward.isDefEq.respectTransparency.types false in
@[no_expose] def genericResize :
    LMS.Resize (0 : R.generic.Section) c ((R.scale c).generic.pull (R.scaleRow c)) where
  toFun {A} x := (dilate c x : R.generic A)
  pos := c.prop
  bijective := bi R c
  dist_eq x y := dist_dilate x y c.prop.le
  le_iff := le R c _
  rk_eq {A} x := by
    change rk (dilate c x : R.generic A) = c * (rk x - rk (0 : R.generic A))
    rw [R.generic.rk_zero, sub_zero, dil_rk]
  map_center A := dilate_zero (X := R.generic A) _
  map_shift x t := dil_shift R c _ x t
  map_act e x := (R.generic.act_dilate e x c).symm
  map_sum {A B} k x y := by
    rw [LMS.pull_sum, scaleRow_sumIso]
    erw [LMS.act_refl]
    exact (R.generic.sum_dilate k x y c).symm
  map_mul x y := by
    rw [LMS.pull_mul, show (R.scaleRow c).mulIso _ _ = Row.Iso.refl _ by rfl]
    erw [LMS.act_refl]
    exact (R.generic.mul_dilate x y c).symm

lemma genericResize_toScore {A : Row R.B} (x : R.generic A) :
    ((R.scaleRow c).row A).toScore (R.genericResize c x) = (A.toScore x).scale c := by
  change A.toScore (dilate c x) = _
  rw [Row.toScore_dilate, Score2.dilate_eq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
