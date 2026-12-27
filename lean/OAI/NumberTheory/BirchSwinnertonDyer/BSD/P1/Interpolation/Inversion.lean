module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Sparse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

namespace Interpolation


open Filter Set MeasureTheory Topology Real
open scoped ContDiff

/-- Cluster transform modelled by Gaussian vertical decay in a strip. -/
structure StripGaussian (b t M : ℝ) (F : ℂ → ℂ) : Prop where
  pos : 0 < b
  nonneg : 0 ≤ M
  analytic (z : ℂ) (hz : |z.re| ≤ b) : AnalyticAt ℂ F z
  bound (z : ℂ) (hz : |z.re| ≤ b) :
    ‖F z‖ ≤ M * exp (-((z.im-t)^2)/2)

/-- Inverse bilateral Laplace transform along the imaginary axis. -/
def inverse (F : ℂ → ℂ) (x : ℝ) : ℂ :=
  (∫ y : ℝ, Complex.exp (-(Complex.I*y)*x) * F (Complex.I*y)) / (2 * π)

namespace StripGaussian

variable {b t M : ℝ} {F : ℂ → ℂ} {z : ℂ} {l k : ℕ}

def cost (b : ℝ) (k : ℕ) : ℝ := exp (k*b + (k+1 : ℝ)^2/2)

lemma cost_pos (b : ℝ) (k : ℕ) : 0 < cost b k := exp_pos _

lemma estimate (h : StripGaussian b t M F) (hz : |z.re| ≤ b) (hl : l ≤ k) :
    ‖(-z)^l * F z‖ ≤ (cost b k * W t ^ k * M) * exp (-|z.im-t|) := by
  have hb := h.pos
  have he : ‖z‖ ≤ W t * exp (b + |z.im-t|) := calc
    _ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ W t * (b + |z.im-t| + 1) := by
      unfold W
      nlinarith [abs_nonneg t, abs_nonneg (z.im-t), abs_sub_abs_le_abs_sub z.im t]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (W_pos t).le
  have hp : ‖(-z)^l‖ ≤ (W t * exp (b + |z.im-t|))^k := by
    rw [norm_pow, norm_neg]
    exact (pow_le_pow_left₀ (norm_nonneg _) he l).trans (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (one_le_W t) (one_le_exp (by positivity))) hl)
  rw [norm_mul]
  refine (mul_le_mul hp (h.bound z hz) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  have hexp :
      exp (k * (b + |z.im-t|)) * exp (-((z.im-t)^2)/2) ≤
        cost b k * exp (-|z.im-t|) := by
    rw [cost, ← exp_add, ← exp_add, exp_le_exp]
    nlinarith [sq_abs (z.im-t), sq_nonneg ((k:ℝ) + 1 - |z.im-t|)]
  linarith only [mul_le_mul_of_nonneg_left hexp (mul_nonneg (pow_nonneg (W_pos t).le k) h.nonneg)]

def K (F : ℂ → ℂ) (l : ℕ) (x : ℝ) (z : ℂ) :=
  Complex.exp (-z*x) * ((-z)^l * F z)

def vertical (σ y : ℝ) : ℂ := σ + Complex.I * y

def integralK (F : ℂ → ℂ) (l : ℕ) (σ x : ℝ) :=
  (∫ y, K F l x (vertical σ y)) / (2*π)

def weight (t y : ℝ) : ℝ := exp (-|y-t|)

lemma weight_int (t : ℝ) : Integrable (weight t) := by
  unfold weight
  simpa using (integrable_exp_neg_abs zero_lt_one).comp_sub_right t

lemma weight_mass (t : ℝ) : ∫ y, weight t y = 2 := by
  simpa [weight] using (integral_sub_right_eq_self (fun y => exp (-1 * |y|)) t).trans
    (integral_exp_neg_abs zero_lt_one)

lemma vertical_re (σ y : ℝ) : (vertical σ y).re = σ := by simp [vertical]

lemma vertical_im (σ y : ℝ) : (vertical σ y).im = y := by simp [vertical]

lemma K_deriv (F : ℂ → ℂ) (l : ℕ) (x : ℝ) (z : ℂ) :
    HasDerivAt (fun x => K F l x z) (K F (l+1) x z) x := by
  unfold K
  convert! (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)).cexp.mul_const _) using 1
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
  ring

variable (h : StripGaussian b t M F) {σ : ℝ}
include h

lemma axis : |(0 : ℝ)| ≤ b := by simpa using h.pos.le

lemma K_diff (hz : |z.re| ≤ b) (l : ℕ) (x : ℝ) :
    DifferentiableAt ℂ (K F l x) z := by
  have := (h.analytic z hz).differentiableAt
  unfold K
  fun_prop

lemma K_bound (hσ : |σ| ≤ b) (hl : l ≤ k) (x y : ℝ) :
    ‖K F l x (vertical σ y)‖ ≤
      (exp (-σ*x) * (cost b k * W t ^ k * M)) * weight t y := by
  rw [K,norm_mul,Complex.norm_exp,mul_assoc (exp _) _ (weight t y)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re, vertical_re]
  have he := h.estimate (z := vertical σ y) (by rwa [vertical_re]) hl
  rw [vertical_im] at he
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le

lemma K_integrable (hσ : |σ| ≤ b) (l : ℕ) (x : ℝ) :
    Integrable (fun y => K F l x (vertical σ y)) := by
  refine ((weight_int t).const_mul _).mono' ?_ (.of_forall (h.K_bound hσ le_rfl x))
  apply Continuous.aestronglyMeasurable
  exact continuous_iff_continuousAt.mpr fun y =>
    (h.K_diff (by rwa [vertical_re]) l x).continuousAt.comp
      (show ContinuousAt (vertical σ) y by unfold vertical; fun_prop)

lemma derivative (l : ℕ) (x : ℝ) :
    HasDerivAt (integralK F l 0) (integralK F (l+1) 0 x) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => K F l x (vertical 0 y))
    (F' := fun x y => K F (l+1) x (vertical 0 y))
    univ_mem (.of_forall (fun x => (h.K_integrable h.axis l x).1))
    (h.K_integrable h.axis l x) (h.K_integrable h.axis (l+1) x).1
    (.of_forall (fun y u _ => ?_))
    ((weight_int t).const_mul (cost b (l+1) * W t ^ (l+1) * M))
    (.of_forall (fun _ _ _ => K_deriv ..))).2.div_const _
  simpa using h.K_bound h.axis (le_refl (l+1)) u y

lemma iterated (l : ℕ) :
    iteratedDeriv l (inverse F) = integralK F l 0 := by
  induction l with
  | zero => ext; simp [inverse, integralK, K, vertical]
  | succ l ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext (fun x => (h.derivative l x).deriv)

lemma smooth : ContDiff ℝ ∞ (inverse F) := by
  have hd (m : ℕ) : Differentiable ℝ (iteratedDeriv m (inverse F)) := by
    rw [h.iterated]
    exact fun x => (h.derivative m x).differentiableAt
  exact contDiff_iff_iteratedDeriv.mpr ⟨fun m _ => (hd m).continuous, fun m _ => hd m⟩

lemma shift (hσ : |σ| ≤ b) (l : ℕ) (x : ℝ) :
    integralK F l 0 x = integralK F l σ x := by
  have hr {r : ℝ} (hr : r ∈ uIcc 0 σ) : |r| ≤ b :=
    abs_le.mpr (uIcc_subset_Icc (abs_le.mp h.axis) (abs_le.mp hσ) hr)
  unfold integralK vertical
  congr 1
  refine vertical_shift (fun z hz => (h.K_diff (hr hz) l x).differentiableWithinAt)
    (h.K_integrable h.axis l x) (h.K_integrable hσ l x) ?_
  intro ε hε
  let C := cost b l * W t ^ l * M
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (cost_pos ..).le (by positivity)) h.nonneg
  have ht : Tendsto (fun u => (exp (b*|x|)*C) * exp (-u)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul (exp (b*|x|)*C))
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  refine ⟨Y + |t|, fun r hr' y hy => (h.K_bound (hr hr') le_rfl x y).trans ?_⟩
  have hx : -r*x ≤ b*|x| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right (hr hr') (abs_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) hC) (exp_pos _).le)
    (hY |y-t| (by linarith [abs_sub_abs_le_abs_sub y t]))

lemma iterated_bound (hl : l ≤ k) (x : ℝ) :
    exp (b*|x|) * ‖iteratedDeriv l (inverse F) x‖ ≤ cost b k * W t ^ k * M := by
  have hb := h.pos
  obtain ⟨σ,hσ,hx⟩ : ∃ σ, |σ| ≤ b ∧ b*|x| = σ*x := by
    rcases le_total 0 x with hx|hx
    · exact ⟨b, by simp [abs_of_pos hb], by rw [abs_of_nonneg hx]⟩
    · exact ⟨-b, by simp [abs_of_pos hb], by rw [abs_of_nonpos hx,mul_neg,neg_mul]⟩
  rw [h.iterated, h.shift hσ, integralK, norm_div, ← mul_div_assoc, hx]
  have hπ : 2 ≤ ‖(2*π : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
    norm_num
    linarith [two_le_pi]
  rw [div_le_iff₀ (by linarith)]
  have h₁ := norm_integral_le_of_norm_le ((weight_int t).const_mul _)
    (.of_forall (h.K_bound hσ hl x))
  refine (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans ?_
  rw [integral_const_mul, weight_mass, ← mul_assoc, ← mul_assoc, ← exp_add,
    neg_mul, add_neg_cancel, exp_zero, one_mul]
  exact mul_le_mul_of_nonneg_left hπ
    (mul_nonneg (mul_nonneg (cost_pos ..).le (by positivity)) h.nonneg)

lemma decay : HasDecay b (fun _ : Unit => inverse F) :=
  ⟨fun _ => h.smooth, fun _ => ⟨_, fun _ => h.iterated_bound le_rfl⟩⟩

lemma imaginary (t' : ℝ) :
    laplace (inverse F) (Complex.I * t') = F (Complex.I * t') := by
  let f (y : ℝ) := F (Complex.I*y)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y =>
    (h.analytic _ (by simpa using h.axis)).continuousAt.comp (by fun_prop)
  have hi : Integrable f := by
    unfold f
    simpa [vertical,K] using h.K_integrable h.axis 0 0
  have hπ : (2*π : ℂ) ≠ 0 := by exact_mod_cast (show 2*π ≠ 0 by positivity)
  have he (x : ℝ) : laplace f (Complex.I*x) = inverse F (-x) * (2*π) := by
    rw [laplace, inverse, div_mul_cancel₀ _ hπ]
    congr 1
    ext1 y
    simp only [f, Complex.ofReal_neg]
    ring_nf
  have hL : Integrable (fun x : ℝ => laplace f (Complex.I*x)) := by
    simp_rw [he]
    exact (h.decay.reflect.integrable h.pos ()).mul_const _
  change _ = f t'
  rw [← laplace_inversion hi hL hc.continuousAt, laplace,
    ← integral_neg_eq_self (μ := volume), ← integral_div]
  congr 1
  ext1 x
  rw [he, ← mul_assoc, mul_div_cancel_right₀ _ hπ, Complex.ofReal_neg]
  ring_nf

/-- Fourier inversion then analyticity on the open strip. -/
theorem transform (hz : |z.re| < b) : laplace (inverse F) z = F z := by
  have hc : Convex ℝ {z : ℂ | |z.re| < b} := by
    simp only [abs_lt, _root_.Set.ofPred_and]
    exact (convex_halfSpace_gt Complex.reCLM.isLinear _).inter
      (convex_halfSpace_lt Complex.reCLM.isLinear _)
  have ht : Tendsto (fun y : ℝ => Complex.I * y) (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hc : ContinuousWithinAt (fun y : ℝ => Complex.I * y) {0}ᶜ 0 := by fun_prop
    simpa using hc.tendsto_nhdsWithin (t := {0}ᶜ) (by simp [MapsTo])
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (U := {z : ℂ | |z.re| < b})
    (fun _ hw => (h.decay.laplaceAt hw ()).analyticAt)
    (fun _ hw => h.analytic _ (le_of_lt hw)) hc.isPreconnected (by simpa using h.pos)
    (ht.frequently (Eventually.of_forall h.imaginary).frequently) hz

theorem jet (hz : |z.re| < b) (k : ℕ) :
    iteratedDeriv k (laplace (inverse F)) z = iteratedDeriv k F z :=
  (show laplace (inverse F) =ᶠ[𝓝 z] F from
    (Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hz)).mono
      fun _ hw => h.transform hw).iteratedDeriv_eq k

omit h in
theorem decay_and_norm {J : Type*} {G : J → ℂ → ℂ} (hM : 0 ≤ M)
    (hG : ∀ j, StripGaussian b t M (G j)) :
    HasDecay b (fun j => inverse (G j)) ∧
    ∀ k, decayNorm b k (fun j => inverse (G j)) ≤ cost b k * W t ^ k * M :=
  hasDecay_and_norm_le _ (fun _ => mul_nonneg
    (mul_nonneg (cost_pos ..).le (by positivity)) hM)
    (fun j => (hG j).smooth)
    (fun _ _ hl j x => (hG j).iterated_bound hl x)

end StripGaussian
end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
