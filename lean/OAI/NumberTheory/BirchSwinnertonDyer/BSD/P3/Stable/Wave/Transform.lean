module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
open Filter Real
open scoped ContDiff Topology

open P1 MeasureTheory

lemma rapid (a : ℝ) : HasDecay a (fun _ : Unit => g) := by
  refine ⟨fun _ => smooth_g, fun k => ?_⟩
  obtain ⟨C, hC, h⟩ := decay k
  refine ⟨C * exp (((a+5+2*k)/2)^2), fun _ x => ?_⟩
  refine (mul_le_mul_of_nonneg_left (h k le_rfl _) (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← exp_add]
  have he : |x|^2 ≤ Y |x| := by
    rw [Y, two_mul, exp_add, ← sq]
    exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith [add_one_le_exp |x|]) _).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith [pi_gt_three]))
  gcongr
  linarith [sq_nonneg ((a+5+2*k)/2 - |x|)]

lemma full (s : ℂ) : LaplaceAt (fun t => (g t : ℂ)) s :=
  (rapid (|s.re|+1)).ofReal.laplaceAt (by linarith) ()

variable {s : ℂ}
open HurwitzZeta

private def mell (s : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s/2-1) * (evenKernel 0 x - 1)

private lemma theta (hs : 1 < s.re) :
    IntegrableOn (mell s) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi 0, mell s x) / 2 = completedRiemannZeta s := by
  have hm := (hurwitzEvenFEPair 0).hasMellin
    (show 1/2 < (s/2).re by rw [Complex.div_ofNat_re]; linarith)
  rw [show (hurwitzEvenFEPair 0).f₀ = 1 by simp [hurwitzEvenFEPair]] at hm
  exact ⟨hm.1, congrArg (· / 2) hm.2⟩

lemma laplace_f (hs : 1 < s.re) :
    Integrable (fun t : ℝ => Complex.exp (s*t) * f t) ∧
    laplace (fun t => f t) s = completedRiemannZeta s / 2 := by
  let u (t : ℝ) := exp (2*t)
  have hu (t) (_ : t ∈ Set.univ) : HasDerivWithinAt u (u t * 2) Set.univ t := by
    simpa [u] using (((hasDerivAt_id' t).const_mul 2).exp)
  have hi : Set.InjOn u Set.univ := fun _ _ _ _ e =>
    mul_left_cancel₀ two_ne_zero (exp_injective e)
  have hr : u '' Set.univ = Set.Ioi 0 := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ _ => exp_pos _))
      (fun x (hx : 0 < x) => ⟨log x / 2, trivial, ?_⟩)
    unfold u; rw [mul_div_cancel₀ _ two_ne_zero, exp_log hx]
  have h (t) : |u t * 2| • mell s (u t) = 4 * (Complex.exp (s*t) * f t) := by
    unfold mell u
    rw [abs_of_pos (by positivity), Complex.real_smul, Complex.cpow_def_of_ne_zero
      (by exact_mod_cast (exp_pos _).ne'), ← Complex.ofReal_log (exp_pos _).le, log_exp, kernel]
    push_cast
    rw [mul_right_comm, ← mul_assoc, ← Complex.exp_add]
    ring_nf
  obtain ⟨hm, em⟩ := theta hs
  rw [← hr, integrableOn_image_iff_integrableOn_abs_deriv_smul .univ hu hi, funext h,
    integrableOn_univ] at hm
  rw [← hr, integral_image_eq_integral_abs_deriv_smul .univ hu hi, funext h,
    setIntegral_univ, integral_const_mul] at em
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num)) _).mp hm, ?_⟩
  unfold laplace
  linear_combination em/2

-- P1 HasDecay.laplace_deriv IBP, here before continuation.
private lemma ibp {F F' : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (F' t) t)
    (hf : Integrable (fun t : ℝ => Complex.exp (s*t) * F t))
    (hf' : Integrable (fun t : ℝ => Complex.exp (s*t) * F' t)) :
    laplace (fun t => F' t) s = -(s * laplace (fun t => F t) s) := by
  have h (t : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (s*t)) (s * Complex.exp (s*t)) t := by
    simpa [mul_comm s (Complex.exp _)] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul s).cexp
  unfold laplace
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => h t) (fun t _ => (hd t).ofReal_comp) hf' _ hf]
  · simp [mul_assoc, integral_const_mul]
  · simpa [← mul_assoc] using! hf.const_mul s

private lemma right (hs : 1 < s.re) :
    laplace (fun t => g t) s = s * (s-1) * (completedRiemannZeta s / 2) := by
  obtain ⟨hf, lf⟩ := laplace_f hs
  have hg := (full s).integrable
  have hp : Integrable (fun t : ℝ => Complex.exp (s*t) * fp t) := by
    have cp : Continuous fp := continuous_iff_continuousAt.mpr fun t => (dfp t).continuousAt
    refine (((hf.comp_sub_right 1).norm).const_mul (exp s.re * 4)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)
    simp only [laplace_kernel_norm, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_mul_mul_comm, ← exp_add, show s.re + s.re*(t-1) = s.re*t by ring]
    gcongr
    exact (fp_le _).trans (by gcongr; exact le_abs_self _)
  have hpp : Integrable (fun t : ℝ => Complex.exp (s*t) * ((g t - fp t : ℝ) : ℂ)) := by
    simpa [mul_sub] using! hg.sub hp
  have ec : (fun t => (g t : ℂ)) =
      (fun t => ((g t - fp t : ℝ) : ℂ)) + fun t => (fp t : ℂ) := by
    funext t; simp
  rw [ec, laplace_add hpp hp, ibp dfp hp hpp, ibp df hf hp, lf]
  ring

lemma transform (h0 : s ≠ 0) (h1 : s ≠ 1) :
    laplace (fun t => g t) s = s * (s-1) * (completedRiemannZeta s / 2) := by
  let X (z : ℂ) := (z * (z-1) * completedRiemannZeta₀ z + 1)/2
  have e {z : ℂ} (a : z ≠ 0) (b : z ≠ 1) : z * (z-1) * (completedRiemannZeta z / 2) = X z := by
    have := sub_ne_zero.mpr (Ne.symm b)
    unfold X
    rw [completedRiemannZeta_eq]
    field_simp
    ring
  rw [e h0 h1]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 2) (g := X)
    (fun z _ => (full z).analyticAt)
    (fun z _ => (((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
      (differentiable_completedZeta₀.analyticAt z)).add analyticAt_const).div_const)
    isPreconnected_univ (Set.mem_univ _) ?_ (Set.mem_univ s)
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : 1 < (2:ℂ).re))] with z hz
  exact (right hz).trans (e (Complex.ne_zero_of_one_lt_re hz) (by rintro rfl; simp at hz))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Wave
