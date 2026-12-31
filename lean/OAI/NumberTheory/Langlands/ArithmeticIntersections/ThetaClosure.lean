module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaTheory.ThetaSpec
import OAI.Analysis.Langlands.LaplaceDecay

/-!
# The positive theta transform

Mellin identity for the original theta series, followed by two integrations by
parts giving P1 scalar:xi. We do the initial calculation sufficiently far to the
right that our easy exponential bounds alone suffice for both tails.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Complex
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace ThetaAux

lemma exp_lower (a x : ℝ) (hx : 0 ≤ x) :
    a*x ≤ Real.exp (2*x) + a^2 := by
  have h := Real.pow_div_factorial_le_exp (2*x) (by positivity) 2
  norm_num [Nat.factorial] at h
  nlinarith [sq_nonneg (x-a)]

lemma integrable_exp_neg_abs :
    Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ, ← (show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  apply IntegrableOn.union
  · exact (integrableOn_exp_Iic 0).congr_fun
      (fun x hx => by rw [abs_of_nonpos hx, neg_neg]) measurableSet_Iic
  · exact (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi

lemma laplaceIntegrable_of_bound {f : ℝ → ℝ} (hf : Continuous f) {z : ℂ} (C : ℝ)
    (h : ∀ x, Real.exp (z.re*x) * |f x| ≤ C * Real.exp (-|x|)) :
    LaplaceIntegrable (fun x => (f x : ℂ)) z := by
  unfold LaplaceIntegrable
  refine (integrable_exp_neg_abs.const_mul C).mono' (by fun_prop) (Eventually.of_forall ?_)
  simpa only [norm_smul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, norm_real,
    Real.norm_eq_abs] using h

lemma laplaceIntegrable_T (i k : ℕ) {z : ℂ} (hz : 3 < z.re) :
    LaplaceIntegrable (fun x => ofReal (iteratedDeriv i (T k) x)) z := by
  obtain ⟨C, hC, hc⟩ := bounded_T i k
  apply laplaceIntegrable_of_bound
    ((contDiff_infty.mp (contDiff_T k) i).continuous_iteratedDeriv i le_rfl)
    (C * Real.exp ((z.re-1/2)^2))
  intro x
  apply le_trans (mul_le_mul_of_nonneg_left (hc x) (Real.exp_pos _).le)
  rw [mul_left_comm, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [envelope, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp_of_le
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    linarith [exp_lower (z.re-1/2) x hx]
  · rw [abs_of_nonpos hx]
    nlinarith [Real.exp_pos (2*x), sq_nonneg (z.re-1/2)]

end ThetaAux

open ThetaAux

lemma thetaB_exp_decay (i : ℕ) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv i thetaB x| ≤ C * Real.exp (-a * |x|) := by
  obtain ⟨K, hK⟩ := thetaB_decay i
  refine ⟨|K| * Real.exp (a^2), by positivity, fun x => (hK x).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul (le_abs_self K) (Real.exp_le_exp_of_le ?_)
    (Real.exp_pos _).le (abs_nonneg _)
  linarith [exp_lower a |x| (abs_nonneg _)]

lemma thetaB_laplaceIntegrable_deriv (i : ℕ) (z : ℂ) :
    LaplaceIntegrable (fun x => ofReal (iteratedDeriv i thetaB x)) z := by
  obtain ⟨C, hC, hc⟩ := thetaB_exp_decay i (|z.re| + 1)
  refine laplaceIntegrable_of_bound
    ((contDiff_infty.mp thetaB_smooth i).continuous_iteratedDeriv i le_rfl)
    C (fun x => ?_)
  apply le_trans (mul_le_mul_of_nonneg_left (hc x) (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le ?_) hC
  have b : z.re * x ≤ |z.re| * |x| := by rw [← abs_mul]; apply le_abs_self
  linarith

lemma thetaB_laplaceIntegrable (z : ℂ) :
    LaplaceIntegrable (fun x => (thetaB x : ℂ)) z := by
  simpa using thetaB_laplaceIntegrable_deriv 0 z

lemma xi_entire : Differentiable ℂ xi :=
  ((differentiable_const _).add
    ((differentiable_id.mul (differentiable_id.sub_const _)).mul
      differentiable_completedZeta₀)).div_const _

lemma xi_eq (s : ℂ) (hs : s ≠ 0) (hs' : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  rw [completedRiemannZeta_eq, xi]
  have := sub_ne_zero.mpr hs'.symm
  field_simp
  ring

namespace ThetaAux

lemma mellin_exp_two (f : ℝ → ℂ) (s : ℂ) :
    mellin f (s/2) = 2 * ∫ x : ℝ, exp (s*x) * f (Real.exp (2*x)) := by
  let g (x : ℝ) := Real.exp (2*x)
  have hd x : HasDerivAt g (Real.exp (2*x)*2) x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).exp
  have hi : Function.Injective g :=
    fun _ _ e => mul_left_cancel₀ (by norm_num) (Real.exp_injective e)
  have hr : g '' univ = Ioi 0 := by
    refine Subset.antisymm (image_subset_iff.mpr (fun x _ => Real.exp_pos _))
      (fun x hx => ⟨Real.log x / 2, trivial, ?_⟩)
    rw [show g _ = Real.exp _ from rfl, mul_div_cancel₀ _ (by norm_num), Real.exp_log hx]
  rw [mellin, ← hr, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hd x).hasDerivWithinAt) hi.injOn, setIntegral_univ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have e : (Real.exp (2*x) : ℂ) * (Real.exp (2*x) : ℂ) ^ (s/2-1) = exp (s*x) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ofReal_exp, ← exp_add]
    push_cast
    ring_nf
  simp only [g, real_smul, abs_of_pos (show 0 < Real.exp (2*x) * 2 by positivity),
    ofReal_mul, ofReal_ofNat, smul_eq_mul, ← e]
  ring

open HurwitzZeta

lemma completed_eq (s : ℂ) (hs : 1 < s.re) :
    completedRiemannZeta s =
    ∫ x : ℝ, exp (s*x) * ((evenKernel 0 (Real.exp (2*x)) : ℂ) - 1) := by
  have h := ((hurwitzEvenFEPair 0).hasMellin
    (show (hurwitzEvenFEPair 0).k < (s/2).re by
      change 1/2 < _
      simp; linarith)).2
  rw [completedRiemannZeta, completedHurwitzZetaEven, ← h, mellin_exp_two,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  simp [hurwitzEvenFEPair]

lemma laplace_T (z : ℂ) (hz : 1 < (1/2+z).re) :
    2 * laplace (fun x => (T 0 x : ℂ)) z = completedRiemannZeta (1/2+z) := by
  rw [laplace, completed_eq _ hz, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have e := congrArg ofReal (T_zero_eq x)
  rw [ofReal_mul, ofReal_ofNat, ofReal_mul, ofReal_sub, ofReal_one, ofReal_exp] at e
  rw [smul_eq_mul, mul_left_comm, e, ← mul_assoc, ← exp_add, ofReal_div, ofReal_ofNat]
  ring_nf

lemma iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun x => (f x : ℂ)) = fun x => ofReal (iteratedDeriv n f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    have hd := (hf.differentiable_iteratedDeriv n
      (by exact_mod_cast (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n))) x).hasDerivAt
    exact (ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv

lemma thetaB_laplace_right (z : ℂ) (hz : 3 < z.re) :
    laplace (fun x => (thetaB x : ℂ)) z = xi (1/2+z) := by
  let F (x : ℝ) := (T 0 x : ℂ)
  have hi (i : ℕ) : LaplaceIntegrable (iteratedDeriv i F) z := by
    rw [iteratedDeriv_ofReal (contDiff_T 0) i]
    exact laplaceIntegrable_T i 0 hz
  have hd : ContDiff ℝ (2 : ℕ) F :=
    ofRealCLM.contDiff.comp (contDiff_infty.mp (contDiff_T 0) 2)
  have e : (fun x => (thetaB x : ℂ)) =
      (fun x => iteratedDeriv 2 F x - (1/4 : ℂ) • F x) := by
    ext x : 1
    unfold F
    rw [iteratedDeriv_ofReal (contDiff_T 0)]
    dsimp only
    rw [deriv2_T]
    push_cast
    rw [smul_eq_mul, add_sub_cancel_right]
  have hs : 1 < (1/2+z).re := by simp; linarith
  have h0 : 1/2+z ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have h1 : 1/2+z ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hF : LaplaceIntegrable F z := by simpa using hi 0
  rw [e, laplace_sub (hi 2) (hF.const_smul _), laplace_const_smul,
    laplace_iteratedDeriv hd (fun i _ => hi i), smul_eq_mul, smul_eq_mul, xi_eq _ h0 h1,
    ← laplace_T z hs]
  unfold F
  ring

end ThetaAux

lemma thetaB_laplace (z : ℂ) :
    laplace (fun x => (thetaB x : ℂ)) z = xi (1/2+z) := by
  have hl : Differentiable ℂ (laplace (fun x => (thetaB x : ℂ))) := fun _ =>
    (hasDerivAt_laplace (Eventually.of_forall thetaB_laplaceIntegrable)).differentiableAt
  have hr : Differentiable ℂ (fun z => xi (1/2+z)) :=
    xi_entire.comp ((differentiable_const _).add differentiable_id)
  apply (hl.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hr.differentiableOn.analyticOnNhd isOpen_univ)
    isPreconnected_univ (mem_univ (4 : ℂ)) _ (mem_univ z)
  filter_upwards [continuous_re.continuousAt (Ioi_mem_nhds
    (by norm_num : (3:ℝ) < (4:ℂ).re))] with z hz
  exact thetaB_laplace_right z hz

lemma thetaB_zero_iff (t : ℝ) :
    angFT (fun x => (thetaB x : ℂ)) t = 0 ↔ riemannZeta (1/2 + I*t) = 0 := by
  let s := 1/2 + I*t
  have hr : s.re = 1/2 := by simp [s]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  have hs1 : s ≠ 1 := by intro h; rw [h] at hr; norm_num at hr
  rw [angFT, thetaB_laplace, xi_eq s hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  have hg : s.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hr]; norm_num)
  rw [div_eq_zero_iff, mul_eq_zero, mul_eq_zero, div_eq_zero_iff]
  simp only [hs0, sub_ne_zero.mpr hs1, hg, two_ne_zero, or_self, false_or, or_false]

lemma integrable_thetaB : Integrable thetaB := by
  exact (laplaceIntegrable_zero.mp (thetaB_laplaceIntegrable 0)).re

lemma zeta_half_ne_zero : riemannZeta (1/2) ≠ 0 := by
  have pos := integral_pos_of_integrable_nonneg_nonzero thetaB_smooth.continuous
    integrable_thetaB (fun x => (thetaB_pos x).le) (thetaB_pos 0).ne'
  have e := (thetaB_zero_iff 0).not
  rw [angFT, ofReal_zero, mul_zero, add_zero, laplace_zero, integral_complex_ofReal] at e
  exact e.mp (ofReal_ne_zero.mpr pos.ne')

theorem thetaTheory : ThetaTheory where
  pos := thetaB_pos
  even := thetaB_even
  smooth := thetaB_smooth
  decay := thetaB_decay
  integrable := thetaB_laplaceIntegrable
  laplace_eq := thetaB_laplace
  xi_eq := xi_eq
  xi_entire := xi_entire
  zero_iff := thetaB_zero_iff
  zeta_ne_zero := zeta_half_ne_zero

end OAI.NumberTheory.Langlands.ArithmeticIntersections
