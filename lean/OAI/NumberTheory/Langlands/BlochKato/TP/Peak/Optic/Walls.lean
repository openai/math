module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Optic.Delta
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaProjection

/-! Null boundaries and finite mass. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

namespace Optic

open Filter Topology _root_.MeasureTheory Bose NNReal

variable {ι : Type}

open ArithmeticIntersections.Measurements
open scoped RealInnerProductSpace

variable [Fintype ι]

theorem cont_axis (d : Dir ι) : Continuous d.val := by
  rw [← funext (inner_axis d)]
  exact continuous_const.inner continuous_id'

theorem axis_ae (d : Dir ι) (b : ℝ) : ∀ᵐ x ∂(Λ (Mom ι)), d.val x ≠ b := by
  have ne : axis d ≠ 0 := by
    intro h
    have := axis_rad d
    rw [h, PiLp.zero_apply] at this
    cases e : d.plus <;> simp [e,sign] at this
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change Λ (Mom ι) (d.val ⁻¹' {b}) = 0
  rw [← Measure.map_apply (cont_axis d).measurable (measurableSet_singleton _),
    ← funext (inner_axis d), map_Λ_inner ne]
  simp

theorem regular_ae (P : Plot ι) (a : ℝ) : ∀ᵐ x ∂(Λ (Mom ι)), regular P a x :=
  (axis_ae ⟨.vert,true⟩ a).and <|
    eventually_all.mpr fun t : Tests P => axis_ae t.val.1 t.val.2

theorem cont_rad : Continuous (rad (ι := ι)) := cont_axis ⟨.vert,true⟩

theorem region_meas (P : Plot ι) (a : ℝ) : MeasurableSet (P.region a) := by
  have eq : P.inside = ⋂ t : Tests P, {x | t.val.1.val x < t.val.2} := by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun h t => h _ _ (List.mem_toFinset.mp t.property),
      fun h d b hm => h ⟨(d,b),List.mem_toFinset.mpr hm⟩⟩
  rw [Plot.region, eq]
  exact (measurableSet_lt measurable_const cont_rad.measurable).inter <|
    MeasurableSet.iInter fun t => measurableSet_lt (cont_axis _).measurable measurable_const

variable {a : ℝ} (ha : 0 < a)
include ha

private theorem rad_finite : Λ (Mom ι) {x | a < rad x} < ⊤ := by
  apply Λ_lt_top
  intro h
  have le : a ≤ rad (0 : Mom ι) :=
    closure_minimal (fun _ hx => le_of_lt hx)
      (isClosed_le continuous_const cont_rad) h
  exact ha.not_ge le

theorem guard (c : ℝ) : Integrable ((band a).indicator (fun _ => c)) (Λ (Mom ι)) :=
  (integrable_indicator_iff (measurableSet_lt measurable_const cont_rad.measurable)).mpr <|
    integrableOn_const (rad_finite (half_pos ha)).ne

theorem region_finite (P : Plot ι) : Λ _ (P.region a) < ⊤ :=
  lt_of_le_of_lt (measure_mono Set.inter_subset_left) (rad_finite ha)

theorem rad_integrable (P : Plot ι) (cap : P.capped a) :
    IntegrableOn rad (P.region a) (Λ (Mom ι)) := by
  obtain ⟨C,h⟩ := cap
  refine IntegrableOn.of_bound (region_finite ha P) cont_rad.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (region_meas P a)] with x hx
  rw [Real.norm_of_nonneg (ha.trans hx.1).le]
  exact h x hx

theorem gain_integrable (B : Bundle ι) (c : ℝ≥0) (h : ℝ) :
    Integrable (gain a B c h) (Λ (Mom ι)) := by
  rw [gain,integrable_indicator_iff (region_meas _ _)]
  refine IntegrableOn.of_bound (region_finite ha _) (Continuous.aestronglyMeasurable ?_)
    (max 0 (h-B.base)) ?_
  · have top_ct : Continuous (top B) :=
      continuous_const.max (continuous_const.sub (continuous_const.mul cont_rad))
    exact continuous_const.max ((continuous_const.sub (continuous_const.mul cont_rad)).sub top_ct)
  · filter_upwards [ae_restrict_mem (region_meas B.plot a)] with x hx
    rw [Real.norm_of_nonneg (le_max_left ..)]
    exact max_le_max le_rfl (sub_le_sub
      (sub_le_self _ (mul_nonneg c.coe_nonneg (ha.trans hx.1).le)) (le_max_left ..))

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
