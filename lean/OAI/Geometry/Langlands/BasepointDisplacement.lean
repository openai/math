module

public import OAI.NumberTheory.Langlands.BTGaussian
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Dilation of basepoint displacement -/

public section

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands
open _root_.MeasureTheory ProbabilityTheory

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
    [MetricSpace X] [BTMetric X] [BT.Flat X] [Zero X] [CAT0Cone X]

theorem displacement_zero_dilate (x : X) {r : ℝ} (hr : 0 ≤ r) :
    displacement 0 (dilate r x) = (displacement 0 x).map (r * ·) := by
  rcases le_or_gt r 1 with hu | hl
  · rw [← interp_zero_left _ hr hu]
    exact BT.displacement_left_interp _ _ hr hu
  have hn : r ≠ 0 := (by linarith : 0 < r).ne'
  have hr' := inv_nonneg.mpr hr
  have hu' := inv_le_one_of_one_le₀ hl.le
  have h := BT.displacement_left_interp 0 (dilate r x) hr' hu'
  rw [interp_zero_left _ hr' hu', dilate_dilate _ hr' hr, inv_mul_cancel₀ hn,
    one_dilate] at h
  rw [h, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : (r * ·) ∘ (r⁻¹ * ·) = id := funext fun y => mul_inv_cancel_left₀ hn y
  rw [e,Measure.map_id]

theorem isGaussian_displacement_zero_dilate {x : X} (hx : IsGaussian (displacement 0 x))
    {r : ℝ} (hr : 0 ≤ r) : IsGaussian (displacement 0 (dilate r x)) := by
  rw [displacement_zero_dilate x hr]
  change IsGaussian (Measure.map (r • ContinuousLinearMap.id ℝ ℝ) _)
  infer_instance

end OAI.Geometry.Langlands
