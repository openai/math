module

public import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Laplace transforms used for PNT

We transfer the integral formula on ℒ-series to log scale. Applied to constant
coefficients and von Mangoldt, this allows us to handle the zeta function and
its logarithmic derivative somewhat in parallel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex Set Filter Asymptotics

namespace OAI.NumberTheory.Beal.PrimeEstimate

def lap (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, (f x : ℂ) * exp (-s*x)

structure Growth (f : ℝ → ℝ) (a C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, 0 ≤ x → |f x| ≤ C * Real.exp (a*x)

variable {f g : ℝ → ℝ} {a C D : ℝ} {s : ℂ}

lemma Growth.nonneg (h : Growth f a C) : 0 ≤ C := by
  simpa using (abs_nonneg _).trans (h.bound 0 le_rfl)

lemma Growth.bound_mul (h : Growth f a C) (s : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ‖(f x : ℂ) * exp (-s*x)‖ ≤ C * Real.exp ((a-s.re)*x) := by
  rw [norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re,norm_real, Real.norm_eq_abs,
    sub_eq_add_neg, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound x hx) (by positivity)

lemma Growth.integrable (h : Growth f a C) (hs : a < s.re) :
    Integrable (fun x : ℝ => (f x : ℂ) * exp (-s*x)) (volume.restrict (Ioi 0)) := by
  have hm := h.meas
  exact ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C).mono'
    (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)

lemma Growth.norm_lap (h : Growth f a C) (hs : a < s.re) :
    ‖lap f s‖ ≤ C / (s.re - a) := by
  apply (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)).trans
  rw [integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr hs), mul_zero, Real.exp_zero,
    neg_div, ← div_neg, neg_sub, mul_one_div]

lemma Growth.differentiable (h : Growth f a C) (hs : a < s.re) :
    DifferentiableAt ℂ (lap f) s := by
  have hm := h.meas
  let b := (s.re-a)/4
  have hb : 0 < b := by unfold b; linarith
  have hn : {z : ℂ | a + 2*b < z.re} ∈ nhds s :=
    (isOpen_lt continuous_const continuous_re).mem_nhds
      (show a + 2*b < s.re by unfold b; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => (f x : ℂ) * exp (-z*x)) hn
    (Eventually.of_forall fun _ => ?_) (h.integrable hs)
    (F' := fun z x => (f x : ℂ) * exp (-z*x) * (-(x : ℂ))) ?_ ?_
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).integrable.const_mul (C/b))
    ?_).2.differentiableAt
  · fun_prop
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    change 0 < x at hx
    change a + 2 * b < z.re at hz
    have hc := h.nonneg
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hx.le]
    have hx' : x ≤ b⁻¹ * Real.exp (b*x) :=
      (le_inv_mul_iff₀ hb).mpr (by linarith [Real.add_one_le_exp (b*x)])
    calc
      _ ≤ (C * Real.exp ((a-z.re)*x)) * (b⁻¹ * Real.exp (b*x)) :=
        mul_le_mul (h.bound_mul z x hx.le) hx' hx.le (by positivity)
      _ = C/b * Real.exp ((a-z.re+b)*x) := by rw [add_mul, Real.exp_add]; ring
      _ ≤ C/b * Real.exp (-b*x) := by gcongr; linarith
  · refine Eventually.of_forall fun x z _ => ?_
    simpa [← mul_assoc] using
      (((hasDerivAt_id' z).neg.mul_const (x : ℂ)).cexp.const_mul (f x : ℂ))

lemma Growth.sub (hf : Growth f a C) (hg : Growth g a D) :
    Growth (fun x => f x - g x) a (C+D) :=
  ⟨hf.meas.sub hg.meas, fun x hx => by
    rw [add_mul]; exact (abs_sub _ _).trans (add_le_add (hf.bound x hx) (hg.bound x hx))⟩

lemma growth_exp : Growth Real.exp 1 1 :=
  ⟨Real.measurable_exp, fun x _ => by rw [abs_of_pos (Real.exp_pos _), one_mul, one_mul]⟩

lemma lap_sub_exp (hf : Growth f 1 C) (hs : 1 < s.re) :
    lap (fun x => f x - Real.exp x) s = lap f s - 1/(s-1) := by
  have he : lap Real.exp s = 1/(s-1) := by
    have he (x : ℝ) : (Real.exp x : ℂ) * exp (-s * x) = exp ((1-s)*x) := by
      rw [ofReal_exp, ← exp_add]
      congr 1
      ring
    simp_rw [lap, he]
    rw [integral_exp_mul_complex_Ioi (by simpa using hs)]
    rw [← neg_sub s 1]
    simp only [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
  rw [← he]
  unfold lap
  simp only [ofReal_sub, sub_mul]
  exact integral_sub (hf.integrable hs) (growth_exp.integrable hs)

lemma lseries_lap (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hf : Growth f 1 C)
    (he : ∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) (hs : 1 < s.re) :
    LSeries (fun n => (c n : ℂ)) s = s * lap f s := by
  have hi : Real.exp '' Ioi 0 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Real.one_lt_exp_iff.mpr hx
    · intro (ht : 1 < t)
      exact ⟨Real.log t,Real.log_pos ht,Real.exp_log (by linarith)⟩
  rw [LSeries_eq_mul_integral_of_nonneg c zero_le_one hs _ hc, ← hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  · congr 1
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [abs_of_pos (Real.exp_pos _), real_smul, he, ofReal_sum, mul_left_comm,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← ofReal_log (Real.exp_pos x).le, Real.log_exp, ofReal_exp, ← exp_add]
    rw [show (x : ℂ) + (x : ℂ)* -(s+1) = -s*x by ring]
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := hf.bound _ (Real.log_nonneg hn')
    rw [he,one_mul,Real.exp_log (by linarith), Nat.floor_natCast] at h
    simpa [Real.norm_eq_abs] using h

end OAI.NumberTheory.Beal.PrimeEstimate
