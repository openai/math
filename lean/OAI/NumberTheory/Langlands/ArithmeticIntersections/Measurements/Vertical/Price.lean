module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
public import OAI.NumberTheory.Langlands.Bose.NuAPI

/-! Increment cost calculations. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open _root_.MeasureTheory Bose Bose.Scalar Filter Topology

variable {ι : Type} [Fintype ι] {b : ℝ}
  (r : AffineEnd Plane) (v : ι → AffineEnd Plane) (d : AffineEnd Plane)

public theorem incrementPrice_nonneg : 0 ≤ incrementPrice b r v d :=
  integral_nonneg fun _ => le_max_right _ _

/-- When scalar pressure is finite, increment is a difference. -/
public theorem press_eq {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N) (a : Apt N)
    [ScalarAPI] (hb : 0 < b)
    (hv : ∀ i, (v i).2 < r.2) (hd : d.2 < r.2) :
    (⨆ n, model c.ordinary a.site b r v d 0 n n) =
      (⨆ n, model c.ordinary a.site b r v d 0 n 0) + ↑(incrementPrice b r v d) := by
  have h := ScalarAPI.law c.ordinary_law rfl a.site (c.ordinary_gap _) hb r v hv d
  rw [h.with_last hd, h.without_last, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  apply (sub_eq_iff_eq_add'.mp ?_)
  rw [← integral_sub (h.integrable_with hd) h.integrable_without]
  unfold incrementPrice
  apply integral_congr_ae
  filter_upwards with z
  rw [sub_sub_sub_cancel_right, sup_sub, sub_self, sup_comm]

private theorem meas :
    Continuous (fun z => max (aff d z - peak r v z) 0) := by
  unfold aff peak
  simp only [aff]
  fun_prop

open scoped RealInnerProductSpace in
private theorem bound (z : Plane) :
    ‖max (aff d z - peak r v z) 0‖ ≤
      max (⟪d.1 - r.1, z⟫ - (r.2-d.2)) 0 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..), inner_sub_left]
  have : aff r z ≤ peak r v z := ((peak_le_iff ..).mp le_rfl).1
  exact max_le_max (by unfold aff at *; linarith) le_rfl

variable [NuAPI]

public theorem integrable_increment (hd : d.2 < r.2) :
    Integrable (fun z => max (aff d z - peak r v z) 0) (nu Plane b) :=
  ((NuAPI.law Plane).integrable_call _ _ (sub_pos.mpr hd)).mono'
    (meas ..).aestronglyMeasurable (.of_forall (bound r v d))

/-- As a function of old non-root endpoints. -/
public theorem continuous_incrementPrice (hd : d.2 < r.2) :
    Continuous (fun v : ι → AffineEnd Plane => incrementPrice b r v d) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun w => (meas r w d).aestronglyMeasurable)
    (.of_forall fun w => .of_forall (bound r w d))
    ((NuAPI.law Plane).integrable_call _ _ (sub_pos.mpr hd)) ?_
  filter_upwards with z
  suffices Continuous (fun w : ι → AffineEnd Plane => max (aff d z - peak r w z) 0) from
    this.continuousAt
  refine (continuous_const.sub ?_).max continuous_const
  unfold peak
  refine Continuous.finset_sup'_apply _ ?_
  rintro (_|j) _ <;> simp only [Option.elim_none, Option.elim_some, aff] <;> fun_prop

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
