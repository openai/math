module
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Holomorphy under the integral sign. -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral
open Filter MeasureTheory Metric Set Topology

variable {Ω E : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

theorem hasDerivAt_integral {x : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 x) {f : ℂ → Ω → E} {μ : Measure Ω}
    (hm : ∀ z ∈ s, AEStronglyMeasurable (f z) μ) {b : Ω → ℝ} (hb : Integrable b μ)
    (h : ∀ᵐ w ∂μ, ∀ z ∈ s, DifferentiableAt ℂ (f · w) z ∧ ‖f z w‖ ≤ b w) :
    HasDerivAt (fun z => ∫ w, f z w ∂μ) (∫ w, deriv (f · w) x ∂μ) x := by
  have hx := mem_of_mem_nhds hs
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have hi (z : ℂ) (hz : z ∈ s) : Integrable (f z) μ :=
    hb.mono' (hm z hz) (h.mono fun _ hw => (hw z hz).2)
  rw [hasDerivAt_iff_tendsto_slope]
  have sp : s ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds hs
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun z w => slope (f · w) x z)
    (f := fun w => deriv (f · w) x) (l := 𝓝[≠] x)
    _ ?_ ?_ ((hb.add hb).div_const r) ?_).congr' ?_
  · filter_upwards [sp] with z hz
    simp_rw [slope_def_module]
    exact ((hm _ hz).sub (hm _ hx)).const_smul ((z - x)⁻¹)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), self_mem_nhdsWithin]
      with z hz (hne : z ≠ x)
    filter_upwards [h] with w hw
    rw [slope_def_module, norm_smul, norm_inv, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
      inv_mul_le_iff₀ (dist_pos.mpr hne), mul_comm (dist z _)]
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := (f · w))
      (fun y hy => (hw y (hrs hy)).1.differentiableWithinAt) ?_ hz
    intro y hy
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hw y (hrs hy)).2 (hw x hx).2)
  · exact h.mono fun _ hw => hasDerivAt_iff_tendsto_slope.mp (hw x hx).1.hasDerivAt
  · filter_upwards [sp] with z hz
    simp_rw [slope_def_module, integral_smul, integral_sub (hi _ hz) (hi _ hx)]

/-- Dominated holomorphy under the integral sign. -/
theorem differentiableAt_integral {x : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 x) {f : ℂ → Ω → E} {μ : Measure Ω}
    (hm : ∀ z ∈ s, AEStronglyMeasurable (f z) μ) {b : Ω → ℝ} (hb : Integrable b μ)
    (h : ∀ᵐ w ∂μ, ∀ z ∈ s, DifferentiableAt ℂ (f · w) z ∧ ‖f z w‖ ≤ b w) :
    DifferentiableAt ℂ (fun z => ∫ w, f z w ∂μ) x :=
  (hasDerivAt_integral hs hm hb h).differentiableAt

end OAI.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral
