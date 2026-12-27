module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Whorl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Snow

/-!
# Sector majorant for raw lattice kernels

Polynomial in ‖z‖, times a fixed summable lattice weight.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


open Sector
open Complex (I)

variable {z : ℂ} {v : Row ℤ} {r : ℝ}

lemma reed_ne (hz : 0 < z.im) (hv : v ≠ 0) : reed z v ≠ 0 :=
  div_ne_zero (vz_ne hv hz) (Complex.ofReal_ne_zero.mpr (by positivity))

lemma reed_I (v) : reed I v = vz v I := by simp [reed]

lemma reed_bound (hz : z ∈ wide) (v) :
    ‖reed I v‖ ≤ 5 * thickness z * ‖reed z v‖ := by
  have h : ‖(v 0 : ℂ)‖ * z.im ≤ ‖vz v z‖ := by
    simpa [vz,abs_of_pos (pos hz)] using Complex.abs_im_le_norm (vz v z)
  have k : Real.sqrt z.im ≤ thickness z := by
    have := Real.sq_sqrt (pos hz).le
    nlinarith [thickness_one z, Complex.im_le_norm z, show thickness z = 1 + ‖z‖ from rfl]
  calc
    _ = ‖vz v z + (v 0 : ℂ) * (I-z)‖ := by rw [reed_I]; congr 1; unfold vz; ring
    _ ≤ ‖vz v z‖ + ‖(v 0 : ℂ)‖ * (4*z.im) := by
      apply (norm_add_le ..).trans
      rw [norm_mul]
      gcongr
      exact (norm_sub_le I z).trans (by rw [Complex.norm_I]; exact thickness_le hz)
    _ ≤ 5 * ‖vz v z‖ := by linarith
    _ = 5 * Real.sqrt z.im * ‖reed z v‖ := by
      have : 0 < Real.sqrt z.im := Real.sqrt_pos.mpr (pos hz)
      rw [reed,norm_div, Complex.norm_real, Real.norm_of_nonneg this.le]
      field_simp
    _ ≤ _ := by gcongr

open scoped Classical in
def grit (r : ℝ) (v : Row ℤ) := if v = 0 then 1 else ‖reed I v‖ ^ (-r)

lemma grit_pos (r v) : 0 < grit r v := by
  unfold grit
  split
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (reed_ne (by simp) (by assumption))) _

lemma grit_summable (hr : 2 < r) : Summable (grit r) := by
  have h := pin_normal 0 (T := {I}) isCompact_singleton (by simp) (s := r) hr
  apply (h.summable (Set.mem_singleton I)).norm.congr_cofinite
  filter_upwards [eventually_cofinite_ne 0] with v hv
  rw [grit,_root_.ite_eq_right hv,pin,norm_spoke _ _ (reed_ne (by simp) hv)]
  rfl

lemma reed_grit (hz : z ∈ wide) (hr : 0 ≤ r) (hv : v ≠ 0) :
    ‖reed z v‖ ^ (-r) ≤ 5^r * thickness z ^ ⌈r⌉ * grit r v := by
  have p := thickness_pos z
  have h : ‖reed I v‖ / (5 * thickness z) ≤ ‖reed z v‖ :=
    (div_le_iff₀' (by positivity)).mpr (reed_bound hz v)
  have k := norm_pos_iff.mpr (reed_ne (z := I) (by simp) hv)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr hr)).trans ?_
  rw [Real.div_rpow k.le (by positivity),grit,_root_.ite_eq_right hv, div_eq_inv_mul,
    Real.rpow_neg (by positivity) r, inv_inv, Real.mul_rpow (by positivity) p.le]
  gcongr
  rw [← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le (thickness_one z) (Int.le_ceil _)

lemma puffy_pin (j : ℤ) {s : ℂ} (hs : 0 ≤ s.re) :
    Puffy Set.univ (fun v z => pin j s z v / grit s.re v) := by
  refine ⟨⌈s.re⌉,fun v _ => ContinuousOn.aestronglyMeasurable ?_ wide_open.measurableSet,
    5 ^ s.re,by positivity,fun v _ z hz => ?_⟩
  · exact fun z hz => (((pin_cont (s := s) j (pos hz) v).comp (f := Prod.mk s)
      (by fun_prop)).div_const _).continuousWithinAt
  have := thickness_pos z
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (grit_pos ..).le,
    div_le_iff₀ (grit_pos ..),pin]
  by_cases hv : v ≠ 0
  · rw [norm_spoke _ _ (reed_ne (pos hz) hv)]
    exact reed_grit hz hs hv
  · push Not at hv
    subst v
    rw [show reed z 0 = 0 by simp [reed,vz],spoke_zero,norm_zero]
    have := grit_pos s.re 0; positivity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
