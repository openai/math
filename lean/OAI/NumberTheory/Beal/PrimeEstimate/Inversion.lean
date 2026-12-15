module

public import OAI.NumberTheory.Beal.PrimeEstimate.Right
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion

/-! # smoothed Perron on log scale, via Fourier inversion -/

@[expose] public section
noncomputable section

open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real

namespace OAI.NumberTheory.Beal.PrimeEstimate

def kernel (s : ℂ) : ℂ := D s / s ^ 2

def integrand (x : ℝ) (s : ℂ) : ℂ := exp ((s-1)*x) * kernel s

lemma error_ii (a b : ℝ) : IntervalIntegrable error volume a b :=
  (Chebyshev.psi_mono.comp Real.exp_monotone).intervalIntegrable.sub
    (Real.continuous_exp.intervalIntegrable _ _)

def smooth (x : ℝ) : ℝ := ∫ t in 0..x, error t

lemma smooth_cont : Continuous smooth :=
  intervalIntegral.continuous_primitive error_ii 0

variable {σ : ℝ}

private def weight (f : ℝ → ℝ) (σ : ℝ) : ℝ → ℂ :=
  (Ioi 0).indicator fun x => f x * exp (-(σ : ℂ)*x)

private lemma weight_transform (f : ℝ → ℝ) (σ t : ℝ) :
    𝓕 (weight f σ) t = lap f ⟨σ,2*π*t⟩ := by
  rw [Real.fourier_eq', lap, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  simp only [weight,smul_eq_mul,Real.inner_apply]
  by_cases h : x ∈ Ioi 0
  · rw [indicator_of_mem h,indicator_of_mem h,mul_left_comm,← exp_add,mk_eq_add_mul_I]
    congr 2
    push_cast
    ring
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

private lemma weight_int_error (h : 1 < σ) : Integrable (weight error σ) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (growth_error.integrable h)

private lemma weight_int_one (h : 1 < σ) : Integrable (weight (fun _ => 1) σ) := by
  have hone : Growth (fun _ => 1) 0 1 := ⟨measurable_const, by simp⟩
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    (hone.integrable (show 0 < σ by linarith))

private def u (σ : ℝ) : ℝ → ℂ :=
  weight error σ ⋆[ContinuousLinearMap.mul ℂ ℂ] weight (fun _ => 1) σ

private lemma u_int (h : 1 < σ) : Integrable (u σ) :=
  (weight_int_error h).integrable_convolution _ (weight_int_one h)

private lemma u_apply {x : ℝ} (σ : ℝ) (hx : 0 ≤ x) :
    u σ x = smooth x * exp (-(σ : ℂ)*x) := by
  rw [u,convolution_def,smooth,intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo,← integral_complex_ofReal,← integral_mul_const,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  simp only [ContinuousLinearMap.mul_apply', weight,indicator,mem_Ioi,mem_Ioo,sub_pos,
    ofReal_one,one_mul]
  split_ifs with h₁ h₂ <;> try simp_all
  rw [mul_assoc,← exp_add]
  ring_nf

private lemma u_cont {x : ℝ} (σ : ℝ) (hx : 0 < x) : ContinuousAt (u σ) x :=
  ((continuous_ofReal.comp smooth_cont).continuousAt.mul (show ContinuousAt
      (fun t : ℝ => exp (-(σ : ℂ)*t)) x by fun_prop)).congr
    ((eventually_ge_nhds hx).mono fun _ h => (u_apply σ h).symm)

lemma line_ne {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  intro he; rw [he,zero_re] at hs; exact lt_irrefl _ hs

private lemma lap_one {s : ℂ} (hs : 0 < s.re) : lap (fun _ => 1) s = 1/s := by
  unfold lap
  simp only [ofReal_one,one_mul]
  rw [integral_exp_mul_complex_Ioi (by simpa using hs),
    ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq]

private lemma transform (h : 1 < σ) (t : ℝ) :
    𝓕 (u σ) t = kernel ⟨σ,2*π*t⟩ := by
  have hs : 0 < (⟨σ,2*π*t⟩ : ℂ).re := (show 0 < σ by linarith)
  rw [u,Real.fourier_mul_convolution_eq (weight_int_error h) (weight_int_one h),
    weight_transform,weight_transform,kernel,D_lap h,lap_one hs]
  have := line_ne hs
  field_simp

lemma norm_sq_mk (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  ring

lemma kernel_right (h : 1 < σ) (h₂ : σ ≤ 2) (v : ℝ) :
    ‖kernel ⟨σ,v⟩‖ ≤ (20/(σ-1)) / (1+v^2) := by
  rw [kernel,norm_div,norm_pow,norm_sq_mk]
  exact div_le_div₀ (div_nonneg (by norm_num) (by linarith)) (D_bound h h₂) (by positivity)
    (add_le_add (by nlinarith) le_rfl)

lemma line_cont (σ : ℝ) : Continuous (fun v : ℝ => (⟨σ,v⟩ : ℂ)) := by
  simp only [mk_eq_add_mul_I]
  fun_prop

lemma kernel_cont (h : 1 < σ) : Continuous (fun v => kernel ⟨σ,v⟩) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have hs : 0 < (⟨σ,v⟩ : ℂ).re := zero_lt_one.trans h
  exact (((D_diff hs (F_ne h)).continuousAt.div (continuousAt_id.pow _) (pow_ne_zero _ (line_ne hs))).comp
    (line_cont σ).continuousAt)

lemma kernel_int (h : 1 < σ) (h₂ : σ ≤ 2) : Integrable (fun v => kernel ⟨σ,v⟩) :=
  (integrable_inv_one_add_sq.const_mul (20/(σ-1))).mono'
    (kernel_cont h).aestronglyMeasurable
    (Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using kernel_right h h₂ v)

lemma integrand_norm (x : ℝ) (s : ℂ) :
    ‖integrand x s‖ = Real.exp ((s.re-1)*x) * ‖kernel s‖ := by
  simp [integrand, norm_exp, mul_re]

lemma integrand_int (h : 1 < σ) (h₂ : σ ≤ 2) (x : ℝ) :
    Integrable (fun v => integrand x ⟨σ,v⟩) :=
  ((kernel_int h h₂).norm.const_mul (Real.exp ((σ-1)*x))).mono'
    ((((line_cont σ).sub continuous_const).mul continuous_const).cexp.mul
      (kernel_cont h)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (integrand_norm _ _).le)

lemma inversion {x : ℝ} (hx : 0 < x) (h : 1 < σ) (h₂ : σ ≤ 2) :
    ((Real.exp (-x) * smooth x : ℝ) : ℂ) =
      |(2*π)⁻¹| • ∫ v : ℝ, integrand x ⟨σ,v⟩ := by
  have hi : Integrable (𝓕 (u σ)) := by
    rw [funext (transform h)]
    exact (kernel_int h h₂).comp_mul_left' (by positivity)
  have he : ((Real.exp (-x) * smooth x : ℝ) : ℂ) = exp (((σ : ℂ)-1)*x) * u σ x := by
    rw [u_apply σ hx.le, mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  rw [he, ← (u_int h).fourierInv_fourier_eq hi (u_cont σ hx), Real.fourierInv_eq',
    ← integral_const_mul, ← Measure.integral_comp_mul_left]
  congr 1
  funext v
  rw [transform h,integrand,smul_eq_mul,← mul_assoc,← exp_add]
  congr 2
  rw [Real.inner_apply,mk_eq_add_mul_I]
  push_cast
  ring

end OAI.NumberTheory.Beal.PrimeEstimate
