module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur.SonarBlur
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur

open MeasureTheory Set
open scoped ContDiff

variable {a : ℝ} {k : ℕ} {f : ℝ → ℝ}

theorem mist_zero : mist a 0 f = f := rfl

theorem mist_succ : mist a (k+1) f = mean a (mist a k f) :=
  Function.iterate_succ_apply' ..

section regularity

theorem mean_def' (x : ℝ) : mean a f x = (∫ t in x-a..x+a, f t) / (2*a) := by
  rw [mean, intervalIntegral.integral_comp_add_left, sub_eq_add_neg]

private theorem prim (hf : ∀ u v, IntervalIntegrable f volume u v) :
    mean a f = fun x => ((∫ t in 0..x+a, f t) - ∫ t in 0..x + -a, f t) / (2*a) := by
  ext
  rw [mean_def', intervalIntegral.integral_interval_sub_left (hf ..) (hf ..), sub_eq_add_neg]

theorem mean_continuous (hf : ∀ u v, IntervalIntegrable f volume u v) :
    Continuous (mean a f) := by
  rw [prim hf]
  have h (b : ℝ) := (intervalIntegral.continuous_primitive hf 0).comp (continuous_id.add_const b)
  exact ((h a).sub (h (-a))).div_const _

theorem mean_hasDerivAt (hf : Continuous f) (x : ℝ) :
    HasDerivAt (mean a f) ((f (x+a) - f (x-a))/(2*a)) x := by
  rw [prim hf.intervalIntegrable, sub_eq_add_neg (b := a)]
  have h (b : ℝ) :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (x+b))
      (hf.stronglyMeasurableAtFilter ..) hf.continuousAt).comp_add_const x b
  exact ((h a).sub (h (-a))).div_const _

theorem mean_contDiff_succ {n : ℕ∞ω} (hn : n ≠ ω) (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1) (mean a f) := by
  have H := mean_hasDerivAt (a := a) hf.continuous
  refine contDiff_succ_iff_deriv.mpr ⟨fun x => (H x).differentiableAt, fun h => (hn h).elim, ?_⟩
  rw [show deriv (mean a f) = _ from funext fun x => (H x).deriv]
  exact ((hf.comp (contDiff_id.add contDiff_const)).sub
    (hf.comp (contDiff_id.sub contDiff_const))).div_const _

theorem mean_contDiff_infty (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (mean a f) :=
  mean_contDiff_succ (by simp) hf

theorem mist_contDiff (hk : 0 < k) (hf : ∀ u v, IntervalIntegrable f volume u v) :
    ContDiff ℝ ((k-1 : ℕ) : ℕ∞ω) (mist a k f) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  rw [Nat.succ_sub_one]
  induction k with
  | zero =>
    rw [mist_succ, mist_zero, Nat.cast_zero, contDiff_zero]
    exact mean_continuous hf
  | succ k ih =>
    rw [mist_succ, Nat.cast_succ]
    exact mean_contDiff_succ (by simp) ih

theorem mist_contDiff_infty (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (mist a k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [mist_succ]; exact mean_contDiff_infty ih

end regularity

section values

variable {x c : ℝ}

theorem mean_mem (ha : 0 < a) (hf : ∀ y, f y ∈ Icc 0 1) :
    mean a f x ∈ Icc 0 1 := by
  have A : 0 < 2*a := by positivity
  unfold mean
  refine ⟨div_nonneg
    (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => (hf _).1)) A.le,
    (div_le_iff₀ A).mpr ((le_abs_self _).trans ?_)⟩
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · intro y _
    rw [Real.norm_eq_abs, abs_of_nonneg (hf _).1]
    exact (hf _).2
  · rw [abs_of_pos (by linarith)]
    linarith

theorem mist_mem (ha : 0 < a) (hf : ∀ y, f y ∈ Icc 0 1) :
    mist a k f x ∈ Icc 0 1 := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih => rw [mist_succ]; exact mean_mem ha (fun _ => ih)

theorem mean_eq (ha : 0 < a) (hf : ∀ y, |y-x| ≤ a → f y = c) :
    mean a f x = c := by
  rw [mean_def', intervalIntegral.integral_congr (g := fun _ => c),
    intervalIntegral.integral_const, smul_eq_mul]
  · apply (div_eq_iff (by positivity : 2*a ≠ 0)).mpr
    ring
  · rw [uIcc_of_le (by linarith)]
    rintro y ⟨h1,h2⟩
    exact hf y (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem mist_eq (ha : 0 < a) (hf : ∀ y, |y-x| ≤ k*a → f y = c) :
    mist a k f x = c := by
  induction k generalizing x with
  | zero => exact hf x (by simp)
  | succ k ih =>
    rw [mist_succ]
    refine mean_eq ha (fun y hy => ih (fun z hz => hf z ?_))
    exact (abs_sub_le z y x).trans ((add_le_add hz hy).trans (by rw [Nat.cast_succ]; linarith))

theorem mean_even (hf : Function.Even f) : Function.Even (mean a f) := by
  intro x
  unfold mean
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) (fun t => f (-x+t))
  simp only [neg_neg, ← neg_add, hf _] at h
  rw [h]

theorem mist_even (hf : Function.Even f) : Function.Even (mist a k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [mist_succ]; exact mean_even ih

end values

section S

def sinhc (z : ℂ) : ℂ := if z = 0 then 1 else Complex.sinh z / z

theorem exp_interval (a : ℝ) (z : ℂ) :
    ∫ t in -a..a, Complex.exp (z*t) = 2*a*sinhc (a*z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sinhc, two_mul]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [integral_exp_mul_complex hz, Complex.ofReal_neg, mul_neg, mul_comm z,
    sinhc, _root_.ite_eq_right (mul_ne_zero ha' hz), Complex.sinh]
  field_simp

theorem sinhc_eq_integral (z : ℂ) :
    sinhc z = (∫ t in (-1:ℝ)..1, Complex.exp (z*t)) / 2 := by
  rw [exp_interval, Complex.ofReal_one, mul_one, one_mul]
  ring

theorem continuous_sinhc : Continuous sinhc := by
  rw [show sinhc = _ from funext sinhc_eq_integral]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
    continuous_const).div_const _
  unfold Function.uncurry
  fun_prop

theorem norm_exp_le {t a : ℝ} (ht : |t| ≤ a) (z : ℂ) :
    ‖Complex.exp (z*t)‖ ≤ Real.exp (a*|z.re|) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  gcongr

theorem sinhc_le (z : ℂ) : ‖sinhc z‖ ≤ Real.exp |z.re| := by
  rw [sinhc_eq_integral, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (1*|z.re|)) ?_).trans (by norm_num)
  rw [uIoc_of_le (by norm_num)]
  exact fun _ ht => norm_exp_le (abs_le.mpr ⟨ht.1.le, ht.2⟩) z

theorem sinhc_le' {z : ℂ} (hz : z ≠ 0) : ‖sinhc z‖ ≤ Real.exp |z.re| / ‖z‖ := by
  rw [sinhc, _root_.ite_eq_right hz, norm_div, Complex.sinh, norm_div, Complex.norm_ofNat]
  gcongr
  refine (div_le_iff₀ (by norm_num)).mpr ((norm_sub_le ..).trans ?_)
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, mul_two]
  exact add_le_add (Real.exp_le_exp.mpr (le_abs_self _)) (Real.exp_le_exp.mpr (neg_le_abs _))

theorem sinhc_mul_le (ha : 0 < a) (z : ℂ) :
    ‖sinhc (a*z)‖ ≤ Real.exp (a*|z.re|) := by
  refine (sinhc_le _).trans ?_
  simp [abs_mul, Complex.mul_re, abs_of_pos ha]

theorem sinhc_pow_le (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) :
    ‖sinhc (a*z)‖^k ≤ Real.exp (k*a*|z.re|) * (1/(a*‖z‖))^k := by
  rw [mul_assoc, Real.exp_nat_mul, ← mul_pow, mul_one_div]
  refine pow_le_pow_left₀ (norm_nonneg _) ((sinhc_le' (mul_ne_zero
    (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0) hz)).trans ?_) _
  simp [abs_mul, Complex.mul_re, abs_of_pos ha]

end S

def box (a : ℝ) : ℝ → ℝ := (Icc (-a) a).indicator (fun _ => 1)

def laplace (f : ℝ → ℝ) (z : ℂ) : ℂ := ∫ t : ℝ, Complex.exp (z*t) * f t

section Transform

private def osc (z : ℂ) (f : ℝ → ℝ) : ℝ → ℂ :=
  fun t => Complex.exp (z*t) * f t

variable {z : ℂ}

private theorem laplace_eq : laplace f z = ∫ t, osc z f t := rfl

private theorem osc_box :
    osc z (box a) = (Icc (-a) a).indicator (fun t => Complex.exp (z*t)) := by
  ext t : 1
  by_cases ht : t ∈ Icc (-a) a <;> simp [osc, box, ht]

private theorem integrable_osc_box : Integrable (osc z (box a)) := by
  rw [osc_box, integrable_indicator_iff measurableSet_Icc]
  exact (show Continuous (fun t : ℝ => Complex.exp (z*t)) by fun_prop).integrableOn_Icc

theorem laplace_box (ha : 0 < a) :
    laplace (box a) z = 2*a*sinhc (a*z) := by
  rw [laplace_eq, osc_box, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), exp_interval]

private theorem osc_mean (ha : 0 < a) :
    osc z (mean a f) =
      fun x => convolution (osc z (box a)) (osc z f) (ContinuousLinearMap.mul ℂ ℂ) volume x /
        (2*a) := by
  ext x : 1
  have fac (t : ℝ) :
      ContinuousLinearMap.mul ℂ ℂ (osc z (box a) t) (osc z f (x-t)) =
        (Icc (-a) a).indicator (fun t => Complex.exp (z*x) * f (x-t)) t := by
    rw [ContinuousLinearMap.mul_apply']
    rw [osc_box]
    by_cases ht : t ∈ Icc (-a) a
    · rw [indicator_of_mem ht, indicator_of_mem ht, osc, ← mul_assoc, ← Complex.exp_add]
      rw [Complex.ofReal_sub, ← mul_add, add_sub_cancel]
    · simp [ht]
  rw [convolution_def]
  simp_rw [fac]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) (fun t => f (x+t))
  simp only [neg_neg, ← sub_eq_add_neg] at h
  rw [h, osc, mean, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_div_assoc]

theorem laplace_mist (ha : 0 < a) (hf : Integrable (fun t : ℝ => Complex.exp (z*t) * f t)) :
    laplace (mist a k f) z = laplace f z * sinhc (a*z)^k := by
  suffices Integrable (osc z (mist a k f)) ∧
    laplace (mist a k f) z = laplace f z * sinhc (a*z)^k from this.2
  induction k with
  | zero =>
    rw [mist_zero, pow_zero, mul_one]
    exact ⟨hf, rfl⟩
  | succ k ih =>
    rw [mist_succ, laplace_eq, osc_mean ha]
    constructor
    · exact (integrable_osc_box.integrable_convolution _ ih.1).div_const _
    · rw [integral_div, integral_convolution _ integrable_osc_box ih.1,
        ContinuousLinearMap.mul_apply', ← laplace_eq, ← laplace_eq,
        laplace_box ha, ih.2, pow_succ]
      apply (div_eq_iff ?_).mpr
      · ring
      · exact mul_ne_zero (by norm_num) (by exact_mod_cast ha.ne')

end Transform

section Spline

def spline (h : ℝ) (k : ℕ) : ℝ → ℝ :=
  mist (h/(4*k)) k (box (h/2))

variable {h x : ℝ}

theorem spline_mem (hh : 0 < h) (hk : 0 < k) : spline h k x ∈ Icc 0 1 := by
  refine mist_mem (by positivity) (fun y => ?_)
  by_cases hy : y ∈ Icc (-(h/2)) (h/2) <;> simp [box, hy]

private theorem quarter (hk : 0 < k) : k*(h/(4*k)) = h/4 := by
  have : (k : ℝ) ≠ 0 := by positivity
  field_simp

theorem spline_one (hh : 0 < h) (hk : 0 < k) (hx : |x| ≤ h/4) : spline h k x = 1 := by
  refine mist_eq (by positivity) ?_
  rw [quarter hk]
  intro y hy
  apply indicator_of_mem
  apply abs_le.mp
  have eb : |y| ≤ |y-x| + |x| := by simpa using abs_sub_le y x 0
  linarith

theorem spline_zero (hh : 0 < h) (hk : 0 < k) (hx : 3*h/4 < |x|) : spline h k x = 0 := by
  refine mist_eq (by positivity) ?_
  rw [quarter hk]
  intro y hy
  apply indicator_of_notMem
  intro hmem
  have eb := abs_le.mpr hmem
  have ec : |x| ≤ |y-x| + |y| := by rw [abs_sub_comm]; simpa using abs_sub_le x y 0
  linarith

theorem spline_contDiff (hk : 0 < k) : ContDiff ℝ ((k-1 : ℕ) : ℕ∞ω) (spline h k) := by
  have : Integrable (box (h/2)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  exact mist_contDiff hk (fun _ _ => this.intervalIntegrable)

theorem laplace_spline (hh : 0 < h) (hk : 0 < k) (z : ℂ) :
    laplace (spline h k) z =
      h * sinhc ((↑(h/2 : ℝ) : ℂ) * z) * sinhc ((↑(h/(4*k) : ℝ) : ℂ) * z) ^ k := by
  rw [spline, laplace_mist (by positivity) integrable_osc_box, laplace_box (by positivity),
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, mul_div_cancel₀ _ (by norm_num)]

theorem laplace_spline_le (hh : 0 < h) (hk : 0 < k) {z : ℂ} (hz : z ≠ 0) :
    ‖laplace (spline h k) z‖ ≤ h * Real.exp (h*|z.re|) * (4*k/(h*‖z‖))^k := by
  rw [laplace_spline hh hk, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh, norm_pow]
  grw [sinhc_mul_le (by positivity), sinhc_pow_le (by positivity) hz]
  rw [quarter hk, ← mul_assoc, mul_assoc h, ← Real.exp_add, ← add_mul, div_mul_eq_mul_div,
    one_div, inv_div]
  gcongr
  linarith

end Spline

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur
