module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Minimal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Roots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Halves
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lower bounds on the three periods (before scaling)
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Real MeasureTheory Set BSDSpec.Elliptic Common

private lemma tangent {u v : ℝ} (h : 0 < u) (k : 0 < u-v) :
    1/√u + v/(2*(√u)^3) ≤ 1/√(u-v) := by
  have hp := Real.sqrt_pos.mpr h
  have kp := Real.sqrt_pos.mpr k
  field_simp
  have a := Real.sq_sqrt h.le
  have b := Real.sq_sqrt k.le
  have c : 0 ≤ (2*√u + √(u-v)) * (√u - √(u-v))^2 := by positivity
  linear_combination c + √(u-v)*b - √(u-v)*a

private lemma oval {a b c : ℝ} (ab : a < b) (bc : b < c) :
    π / √(c - (a+b)/2) ≤ ∫ x in Ioo a b, 1 / √((x-a)*(x-b)*(x-c)) := by
  let m := (a+b)/2
  let d := (b-a)/2
  let u := c-m
  have hd : 0 < d := by unfold d; linarith
  have hu : 0 < u := by unfold u m; linarith
  have pos (t) : 0 < u-d*sin t := by
    have := mul_le_of_le_one_right hd.le (sin_le_one t)
    unfold u m; unfold d at *
    linarith
  let f (t) := m+d*sin t
  have incr : StrictMonoOn f (Icc (-(π/2)) (π/2)) := by
    intro x hx y hy xy
    exact add_lt_add_right (mul_lt_mul_of_pos_left (strictMonoOn_sin hx hy xy) hd) _
  have hπ : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have im : f '' Ioo (-(π/2)) (π/2) = Ioo a b := by
    have a' : f (-(π/2)) = a := by simp [f,m,d]; ring
    have b' : f (π/2) = b := by simp [f,m,d]; ring
    rw [ContinuousOn.image_Ioo_of_strictMonoOn hπ (by fun_prop) incr,a',b']
  have df (t) : HasDerivAt f (d*cos t) t :=
    ((hasDerivAt_sin t).const_mul _).const_add _
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (df t).hasDerivWithinAt) (incr.injOn.mono Ioo_subset_Icc_self)]
  suffices g : π / √u ≤ ∫ t in -(π/2)..π/2, 1 / √(u-d*sin t) by
    apply g.trans_eq
    rw [intervalIntegral.integral_of_le hπ,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have e : (f t-a)*(f t-b)*(f t-c) = (d*cos t)^2 * (u-d*sin t) := by
      let g := d^2*(f t-c)
      linear_combination g * sin_sq_add_cos_sq t
    have hc := mul_pos hd (cos_pos_of_mem_Ioo ht)
    dsimp only
    rw [smul_eq_mul,e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le,abs_of_pos hc]
    have := cos_pos_of_mem_Ioo ht
    field_simp
  have h1 := intervalIntegrable_const (c := 1 / √u) (a := -(π/2)) (b := π/2) (μ := volume)
  have h2 : IntervalIntegrable (fun t => d*sin t/(2*(√u)^3)) volume (-(π/2)) (π/2) :=
    Continuous.intervalIntegrable (by fun_prop) ..
  calc
    _ = ∫ t in -(π/2)..π/2, 1/√u + d*sin t/(2*(√u)^3) := by
      rw [intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const, intervalIntegral.integral_div,
        intervalIntegral.integral_const_mul, integral_sin]
      simp; ring
    _ ≤ _ := intervalIntegral.integral_mono hπ (h1.add h2)
      ((continuous_const.div (by fun_prop) (fun t => (Real.sqrt_pos.mpr (pos t)).ne')).intervalIntegrable ..)
      (fun t => tangent hu (pos t))

public lemma periodE : 4.6 < E.period := by
  obtain ⟨a,b,c,-,ha,ab,bc,-,hc,s,r⟩ := real_roots
  rw [(CM23.halves ab bc (minimal 1)
    (R := fun x => (x-a)*(x-b)*(x-c)) (fun x => by
      rw [← r]
      simp [radicand,W,model]; ring) (by simp)).1.2]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (oval ab bc) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc,lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  have h : √(c-(a+b)/2) < 1.365 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith [pi_gt_d4]

public lemma periodF1 : 1.85 < F1.period := by
  obtain ⟨a,b,c,-,ha,ab,bc,-,-,s,r⟩ := real_roots
  have t : -4*c < -4*b := by linarith
  have w : -4*b < -4*a := by linarith
  rw [(CM23.halves t w (minimal (-4))
    (R := fun x => (x- -4*c)*(x- -4*b)*(x- -4*a)) (fun x => by
      simp [radicand,W,model]
      linear_combination -64 * r (x/(-4))) (by simp)).1.2]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (oval t w) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc,lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  have h : √(-4*a-(-4*c+ -4*b)/2) < 3.3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith [pi_gt_d4]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
