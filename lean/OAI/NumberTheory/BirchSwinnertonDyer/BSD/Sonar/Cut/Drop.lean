module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laplace remainder
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open Filter MeasureTheory Real
open scoped Topology

@[expose] def drop (f : ℝ → ℝ) (x : ℝ) := x * ∫ y in Set.Ioi 0, f y * exp (-x*y)

/-- Weighted absolute integrability ensuring the Laplace remainder tends to zero. -/
structure Light (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  pay : IntegrableOn (fun y => f y / (1+y)) (Set.Ioi 0)

namespace Light
variable {f : ℝ → ℝ} (h : Light f)

private lemma rate {x y : ℝ} (hx' : x ≤ 1) :
    x * exp (-x*y) * (1+y) ≤ 1 := by
  rw [mul_right_comm, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (x*y)]

private lemma cost (f : ℝ → ℝ) {x y : ℝ} (hx' : x ≤ 1) (hy : 0 < y) :
    x * (‖f y‖ * exp (-x*y)) ≤ ‖f y / (1+y)‖ := by
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 1+y), le_div_iff₀ (by positivity)]
  convert! mul_le_mul_of_nonneg_left (rate (y := y) hx') (norm_nonneg (f y)) using 1 <;> ring

include h

lemma tendsto : Tendsto (drop f) (𝓝[>] 0) (𝓝 0) := by
  unfold drop
  simp_rw [← integral_const_mul]
  rw [show (𝓝 (0:ℝ)) = 𝓝 (∫ _ : ℝ in Set.Ioi 0, (0:ℝ)) by simp]
  have m := h.meas
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => by fun_prop) ?_ h.pay.integrable.norm ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul,norm_mul,Real.norm_of_nonneg hx.1.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact cost _ hx.2 hy
  · refine .of_forall fun y => ?_
    have H : Continuous (fun x => x * (f y * exp (-x*y))) := by fun_prop
    simpa using (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

lemma pay_exp {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y => f y * exp (-x*y)) (Set.Ioi 0) := by
  let a := min x 1
  have ha : 0 < a := lt_min hx zero_lt_one
  have m := h.meas
  refine (h.pay.integrable.norm.div_const a).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, le_div_iff₀' ha]
  refine le_trans ?_ (cost f (x := a) (min_le_right ..) hy)
  gcongr
  · exact le_of_lt hy
  · exact min_le_left ..

end Light

variable {f : ℝ → ℝ}

/-- Complex Laplace transform (before multiplication by z). -/
@[expose] def castDrop (f : ℝ → ℝ) (z : ℂ) :=
  ∫ y : ℝ in Set.Ioi 0, f y * Complex.exp (-z*y)

@[expose] def dive (f : ℝ → ℝ) (z : ℂ) := z * castDrop f z

lemma dive_real (f : ℝ → ℝ) (x : ℝ) : dive f x = (drop f x : ℂ) := by
  rw [drop, dive, castDrop, Complex.ofReal_mul, ← integral_complex_ofReal]
  push_cast
  rfl

lemma analytic_castDrop (m : Measurable f)
    (p : ∀ {x : ℝ}, 0 < x → IntegrableOn (fun y => f y * exp (-x*y)) (Set.Ioi 0)) :
    AnalyticOnNhd ℂ (castDrop f) {z | 0 < z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  change 0 < z.re at hz
  let a := z.re/3
  have ha : 0 < a := by unfold a; positivity
  have s : {w : ℂ | 2*a < w.re} ∈ 𝓝 z :=
    Complex.continuous_re.continuousAt (lt_mem_nhds (by unfold a; linarith))
  apply DifferentiableAt.differentiableWithinAt
  unfold castDrop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w y => f y * Complex.exp (-w*y) * (-y)) s
    (.of_forall fun _ => by fun_prop) ?_ (by fun_prop) ?_
    ((p ha).integrable.norm.div_const a) ?_).2.differentiableAt
  · refine (p hz).integrable.mono (by fun_prop) ?_
    exact .of_forall fun y => by simp [Complex.norm_exp]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro w hw
    change 0 < y at hy
    change 2*a < w.re at hw
    simp only [norm_mul, Complex.norm_exp,Complex.norm_real,norm_neg,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re,
      Real.norm_of_nonneg hy.le, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [le_div_iff₀ ha, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    apply le_trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  · exact .of_forall fun y w _ => by simpa [mul_assoc] using
      ((hasDerivAt_id' w).neg.mul_const (y : ℂ)).cexp.const_mul (f y : ℂ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
