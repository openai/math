module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open MeasureTheory Set

variable {R : Arith} [SlopeKit R] {v : Place R} (e : v.Eval)

theorem intervalIntegral_slope (X : R.C) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ a in s..t, e.slope X a = e.trace X t - e.trace X s := by
  rw [eq_sub_iff_add_eq', ← e.integral_slope, ← e.integral_slope,
    ← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le ht]
  exact intervalIntegral.integral_add_adjacent_intervals
    (e.slope_anti _).intervalIntegrable (e.slope_anti _).intervalIntegrable

theorem trace_sub_bounds (X : R.C) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    e.slope X t * (t - s) ≤ e.trace X t - e.trace X s ∧
      e.trace X t - e.trace X s ≤ e.slope X s * (t - s) := by
  rw [← e.intervalIntegral_slope X hs (hs.trans hst)]
  have eq (u : ℝ) : e.slope X u * (t - s) = ∫ _ in s..t, e.slope X u := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [eq, eq]
  exact ⟨intervalIntegral.integral_mono_on hst intervalIntegrable_const
    (e.slope_anti X).intervalIntegrable (fun _ h => e.slope_anti X h.2),
    intervalIntegral.integral_mono_on hst
      (e.slope_anti X).intervalIntegrable intervalIntegrable_const
      (fun _ h => e.slope_anti X h.1)⟩

theorem trace_bounds (X : R.C) {t : ℝ} (ht : 0 ≤ t) :
    e.slope X t * t ≤ e.trace X t ∧ e.trace X t ≤ e.slope X 0 * t := by
  simpa only [e.trace_of_nonpos X le_rfl, sub_zero] using e.trace_sub_bounds X le_rfl ht

theorem slope_iso {X Y : R.C} (i : IsoA X Y) (t : ℝ) :
    e.slope X t = e.slope Y t := by
  rw [slope, slope, funext (e.trace_iso i)]

/-- If the initial slope is bounded and trace meets that bound at s,
slope saturates through every depth strictly less than s. -/
theorem slope_eq_of_trace {X : R.C} {s r : ℝ} (hle : e.slope X 0 ≤ r)
    (h : e.trace X s = r * s) {u : ℝ} (hu : 0 ≤ u) (hus : u < s) :
    e.slope X u = r := by
  apply ((e.slope_anti X hu).trans hle).antisymm
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hus)
  calc
    r * (s - u) = e.trace X s - r * u := by rw [h, mul_sub]
    _ ≤ e.trace X s - e.trace X u :=
      sub_le_sub_left ((e.trace_bounds X hu).2.trans (mul_le_mul_of_nonneg_right hle hu)) _
    _ ≤ _ := (e.trace_sub_bounds X hu hus.le).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
