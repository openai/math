module

public import OAI.NumberTheory.Beal.Sensor.Trajectory

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Residual capacity correction

 The reduction in residual capacity has
limiting value governed by the truncated geometric law. Key for the
multiplexed sensor fee.

The integrals in this file are of a *difference* (no single residual
need be integrable for the limiting measure).
-/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor.Trajectory

open MeasureTheory Set Profile Filter Topology

variable {N : ℕ} (z : Trajectory N) (γ : Fin (N+1) → ℝ)

/-- Reduction of the residual when we turn on the slope perturbation. -/
@[expose] def reduction (T r : ℝ) : ℝ :=
  (z.curve 0 T).resid r - (z.curve γ T).resid r

theorem reduction_eq (T r : ℝ) :
    z.reduction γ T r = (z.curve γ T).cap r - (z.curve 0 T).cap r := by
  rw [reduction, Curve.resid, Curve.resid, full, full]
  abel

theorem measurable_reduction (T : ℝ) : Measurable (z.reduction γ T) :=
  (Curve.measurable_resid _).sub (Curve.measurable_resid _)

theorem line_shift (T r : ℝ) (j : Fin (N+1)) :
    (z.curve γ T).line j r - (z.curve 0 T).line j r = γ j / r := by
  rw [curve_line, curve_line, Pi.zero_apply, zero_div]
  abel

private theorem lid_shift {K : ℝ} (hK : ∀ j, |γ j| ≤ K) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    |(z.curve γ T).lid r - (z.curve 0 T).lid r| ≤ K / r := by
  have h (j : Fin (N+1)) :
      |(z.curve γ T).line j r - (z.curve 0 T).line j r| ≤ K / r := by
    rw [line_shift, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hK j) hr.le
  rw [abs_sub_le_iff]
  constructor
  · rw [(z.curve 0 T).lid_eq r]
    exact (sub_le_sub_right (Curve.lid_le_line ..) _).trans ((abs_sub_le_iff.mp (h _)).1)
  · rw [(z.curve γ T).lid_eq r]
    exact (sub_le_sub_right (Curve.lid_le_line ..) _).trans ((abs_sub_le_iff.mp (h _)).2)

private theorem reduction_le {K : ℝ} (hK : ∀ j, |γ j| ≤ K) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    |z.reduction γ T r| ≤ K / r := by
  rw [reduction_eq, Curve.cap, Curve.cap, full, full]
  refine (abs_min_sub_min_le_max ..).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact z.lid_shift γ hK T hr

theorem integrable_reduction {T : ℝ}
    (h₀ : (z.curve 0 T).Valid) (h : (z.curve γ T).Valid) :
    Integrable (z.reduction γ T) logHaar := by
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => |γ j|)
  exact h₀.radial_resid.logIntegrable_sub h.radial_resid _
    (fun _ => z.reduction_le γ hj T)

private def limiting (r : ℝ) : ℝ :=
  ∑ j, (region z.B j).indicator (fun r => γ j * r⁻¹) r

private theorem ae_limit :
    ∀ᵐ r ∂logHaar, Tendsto (fun T => z.reduction γ T r) atTop (𝓝 (z.limiting γ r)) := by
  filter_upwards [logHaar_ae_pos, ae_winner z.B N] with r hr he
  refine tendsto_const_nhds.congr' ?_
  rcases he with he|⟨j,hj⟩
  · filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
    rw [reduction_eq, z.cap_zero γ h hr he.le, z.cap_zero 0 h₀ hr he.le, sub_zero]
    exact Finset.sum_eq_zero (fun _ _ => indicator_of_notMem
      (fun hk => he.not_ge (region_subset _ _ hk)) _)
  · filter_upwards [z.eventually_cap γ hj, z.eventually_cap 0 hj] with T h h₀
    rw [reduction_eq, h, h₀, line_shift,
      limiting, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [indicator_of_mem hj.mem, div_eq_mul_inv]
    · intro k _ hk
      exact indicator_of_notMem (fun hm => hk (region_unique hm hj.mem)) _

private theorem integral_limiting :
    ∫ r, z.limiting γ r ∂logHaar = (∑ j, prob z.B j * γ j) / z.B.lo := by
  unfold limiting
  rw [integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator (measurableSet_region ..), integral_const_mul, integral_region_inv]
    ring
  · intro j _
    exact (integrable_indicator_iff (measurableSet_region ..)).mpr
      ((integrableOn_region_inv ..).const_mul _)

theorem tends_reduction :
    Tendsto (fun T => ∫ r, z.reduction γ T r ∂logHaar) atTop
      (𝓝 ((∑ j, prob z.B j * γ j) / z.B.lo)) := by
  rw [← integral_limiting]
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => |γ j|)
  refine tendsto_integral_filter_of_dominated_convergence
    ((Ici z.B.lo).indicator (fun r => |γ j| * r⁻¹))
    (Eventually.of_forall fun T => (z.measurable_reduction γ T).aestronglyMeasurable)
    ?_ ?_ (z.ae_limit γ)
  · filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
    filter_upwards [logHaar_ae_pos] with r hr
    by_cases hb : r ∈ Ici z.B.lo
    · rw [indicator_of_mem hb, Real.norm_eq_abs, ← div_eq_mul_inv]
      exact z.reduction_le γ hj T hr
    · have hlt : r < z.B.lo := lt_of_not_ge hb
      rw [indicator_of_notMem hb, reduction_eq, z.cap_zero γ h hr hlt.le,
        z.cap_zero 0 h₀ hr hlt.le, sub_zero, norm_zero]
  · exact (integrable_indicator_iff measurableSet_Ici).mpr
      ((logHaar_integrableOn_Ici_inv z.B.pos).const_mul _)

end OAI.NumberTheory.Beal.Sensor.Trajectory
