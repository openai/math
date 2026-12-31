module

import OAI.Probability.Langlands.Call
public import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
public import OAI.NumberTheory.Langlands.ConeContraction
public import OAI.Probability.Langlands.Capped

/-!
# Old charges along a single ray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open _root_.MeasureTheory BTMetric

variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {S T : LMS C} {A : Row C}

namespace RayCharge

open Geometry.Langlands Probability.Langlands

lemma displacement_abs (sun : S.Solar T) (x : S A) :
    displacement 0 (sun x) = displacement 0 x := by
  apply measure_ext_of_callPayoff (integrable_displacement ..) (integrable_displacement ..)
  intro t
  have eq : dist (sun x) (sun (shift 0 t)) = dist x (shift 0 t) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [sun.map_shift, sun.map_zero, dist_shift_right_sq, dist_shift_right_sq,
      sun.dist_zero, sun.rk_map, S.rk_zero, T.rk_zero, S.mass, T.mass]
  rw [callPayoff_displacement, callPayoff_displacement]
  unfold gap
  conv_lhs => rw [← sun.map_zero A, ← sun.map_shift, ← sun.map_inf_of_dist eq,
    sun.rk_map, sun.rk_map]

variable [S.Cone]

lemma solar_interp (sun : S.Solar T) (x : S A) {M} (hM : 0 < M)
    {t} (ht : 0 ≤ t) (ht' : t ≤ M) :
    sun (dilate t x) = interp 0 (sun (dilate M x)) (t/M) := by
  have e : dist (sun 0) (sun (dilate M x)) = dist 0 (dilate M x) := by
    rw [sun.map_zero, dist_comm, sun.dist_zero, dist_comm]
  rw [← sun.map_zero A, ← map_interp_of_dist_eq sun.dist_le e,
    interp_zero_left _ (div_nonneg ht hM.le) ((div_le_one hM).mpr ht'),
    dilate_dilate _ (div_nonneg ht hM.le) hM.le, div_mul_cancel₀ _ hM.ne']


open BT

variable [BT.AptAPI.{0}]

private lemma scaled (sun : S.Solar T) (x : S A) {M} (hM : 0 < M)
    {s t} (hs : 0 ≤ s) (hs' : s ≤ M) (ht : 0 ≤ t) (ht' : t ≤ M) :
    displacement (sun (dilate s x)) (sun (dilate t x)) =
    (displacement 0 (sun (dilate M x))).map (fun u => (t-s)/M * u) := by
  have : RankCC (T A) := rankCC _
  rw [solar_interp sun x hM hs hs', solar_interp sun x hM ht ht', interp_eq_apt,
    interp_eq_apt, displacement_apt]
  simp only [Ramp.mix_apply _ _ (div_nonneg hs hM.le) ((div_le_one hM).mpr hs'),
    Ramp.mix_apply _ _ (div_nonneg ht hM.le) ((div_le_one hM).mpr ht'),
    Ramp.zero_apply, Ramp.id_apply, mul_zero, zero_add, sub_div, sub_mul]

lemma displacement_pair (sun : S.Solar T) (x : S A) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    displacement (sun (dilate s x)) (sun (dilate t x)) =
      (displacement 0 x).map (fun u => (t-s) * u) := by
  let M := max (max s t) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have h := scaled sun x hM le_rfl hM.le zero_le_one (le_max_right ..)
  rw [zero_dilate, one_dilate, sun.map_zero, displacement_abs, sub_zero] at h
  rw [scaled sun x hM hs (le_max_of_le_left (le_max_left ..)) ht
    (le_max_of_le_left (le_max_right ..)), h, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, ← mul_assoc, ← mul_div_assoc, mul_one]

lemma heat_pair (sun : S.Solar T) (x : S A) {s t} (hs : 0 ≤ s) (hst : s < t) (J : ℝ) :
    thermalZ (displacement (sun (dilate s x)) (sun (dilate t x))) ((t-s)*J) =
      thermalZ (displacement 0 x) J := by
  unfold thermalZ
  rw [displacement_pair sun x hs (hs.trans hst.le), integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_div_mul_left _ _ (sub_pos.mpr hst).ne']

end RayCharge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
