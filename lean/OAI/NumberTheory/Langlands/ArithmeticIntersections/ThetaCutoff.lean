module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.Analysis.Langlands.LaplaceDecay
import OAI.NumberTheory.Langlands.UnitDecay

/-!
# Smooth theta cutoff and decay of its transform on the spectrum

Only one derivative is needed since the unit masses have logarithmic growth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaCutoff

open Analysis.Langlands

open MeasureTheory
open Real Filter
open scoped ContDiff Topology ENNReal

def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

def χ (T x : ℝ) := bump (x/T)

lemma nonneg (T x : ℝ) : 0 ≤ χ T x := bump.nonneg
lemma le_one (T x : ℝ) : χ T x ≤ 1 := bump.le_one

lemma smooth (T : ℝ) : ContDiff ℝ ∞ (χ T) :=
  bump.contDiff.comp (contDiff_id.div_const _)

lemma plateau {T x : ℝ} (hT : 0 < T) (hx : |x| ≤ T/2) : χ T x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hT,
    div_le_iff₀ hT]
  change _ ≤ 1/2 * T
  linarith

lemma outside {T x : ℝ} (hT : 0 < T) (hx : T ≤ |x|) : χ T x = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hT, le_div_iff₀ hT]
  change 1 * T ≤ _
  simpa using hx

lemma deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ T, 1 ≤ T → ∀ x, |deriv (χ T) x| ≤ C := by
  have d : ContDiff ℝ ∞ (⇑bump) := bump.contDiff
  obtain ⟨C, hC⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous
    (d.continuous_deriv (by simp))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun T hT x => ?_⟩
  have e := ((d.differentiable (by simp) (x/T)).hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const T)).deriv
  change deriv (χ T) x = _ at e
  rw [e, abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) _) (hC (x/T))
  have hp : 0 < T := by linarith
  rw [abs_of_pos (by positivity : (0:ℝ) < 1/T), div_le_iff₀ hp]
  simpa using hT

def tail (T x : ℝ) := (1 - χ T x) * thetaB x

lemma tail_smooth (T : ℝ) : ContDiff ℝ ∞ (tail T) :=
  (contDiff_const.sub (smooth T)).mul thetaB_smooth

lemma tail_bound (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T, 1 ≤ T → ∀ x,
      |tail T x| + |deriv (tail T) x| ≤ C * exp (-a*T) * exp (-|x|) := by
  obtain ⟨K, hK, b⟩ := thetaB_exp_decay 0 (2*a+1)
  obtain ⟨L, hL, d⟩ := thetaB_exp_decay 1 (2*a+1)
  rw [iteratedDeriv_zero] at b
  rw [iteratedDeriv_one] at d
  obtain ⟨D, hD, bd⟩ := deriv_bound
  refine ⟨K + (D*K + L), by positivity, fun T hT x => ?_⟩
  by_cases hx : |x| < T/2
  · have h : tail T =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(continuous_norm.continuousAt (x := x))
        (Iio_mem_nhds (show ‖x‖ < T/2 from hx))] with y hy
      rw [tail, plateau (by linarith) (le_of_lt hy), sub_self, zero_mul]
    rw [h.self_of_nhds, h.deriv_eq]
    simp only [deriv_const', abs_zero, add_zero]
    positivity
  have e : deriv (tail T) x =
      -deriv (χ T) x * thetaB x + (1 - χ T x) * deriv thetaB x :=
    ((((smooth T).differentiable (by simp) x).hasDerivAt.const_sub 1).mul
      ((thetaB_smooth.differentiable (by simp) x).hasDerivAt)).deriv
  have c : |1 - χ T x| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [le_one T x], by linarith [nonneg T x]⟩
  rw [mul_assoc, ← exp_add]
  have ex : exp (-(2*a+1)*|x|) ≤ exp (-a*T + -|x|) :=
    exp_le_exp_of_le (by nlinarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ex (by positivity))
  rw [e, tail, abs_mul, add_mul K, add_mul (D*K), mul_assoc D]
  apply add_le_add
  · exact (mul_le_of_le_one_left (abs_nonneg _) c).trans (b x)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_neg, abs_mul]
  exact add_le_add (mul_le_mul (bd _ hT _) (b x) (abs_nonneg _) hD)
    ((mul_le_of_le_one_left (abs_nonneg _) c).trans (d x))

lemma ft_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {g : ℝ → ℝ} (hg : Integrable g) (hb : ∀ x, |f x| + |deriv f x| ≤ g x) :
    Integrable (fun x => (f x : ℂ)) ∧
      ∀ t, (1 + |t|) * ‖angFT (fun x => (f x : ℂ)) t‖ ≤ ∫ x, g x := by
  let F := fun x => (f x : ℂ)
  have d : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have e : deriv F = fun x => Complex.ofReal (deriv f x) := by
    simpa [F] using ThetaAux.iteratedDeriv_ofReal hf 1
  have b x : ‖F x‖ + ‖deriv F x‖ ≤ g x := by rw [e]; simpa [F] using hb x
  have fi : Integrable F :=
    hg.mono' d.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (b x))
  have di : Integrable (deriv F) :=
    hg.mono' (d.continuous_deriv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun x => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (b x))
  refine ⟨fi, fun t => ?_⟩
  change (1 + |t|) * ‖angFT F t‖ ≤ _
  have hd : |t| * ‖angFT F t‖ = ‖angFT (deriv F) t‖ := by
    rw [angFT_deriv (d.differentiable (by simp)) fi di, norm_smul]
    simp
  rw [add_mul, one_mul, hd]
  apply (add_le_add (norm_angFT_le F t) (norm_angFT_le (deriv F) t)).trans
  rw [← integral_add fi.norm di.norm]
  exact integral_mono (fi.norm.add di.norm) hg b

/-- Truncated theta, scaled. -/
def cut (d T x : ℝ) : ℝ := d * χ T x * thetaB x

lemma cut_smooth (d T : ℝ) : ContDiff ℝ ∞ (cut d T) :=
  (contDiff_const.mul (smooth T)).mul thetaB_smooth

lemma cut_support (d : ℝ) {T : ℝ} (hT : 0 < T) :
    Function.support (cut d T) ⊆ Metric.closedBall 0 T := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_contra! hb
  exact hx (by simp [cut, outside hT hb.le])

lemma cut_integrable (d : ℝ) {T : ℝ} (hT : 0 < T) : Integrable (cut d T) :=
  (cut_smooth d T).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (cut_support d hT))

lemma cut_ft_bound (d a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T, 1 ≤ T → ∀ t : ℝ, riemannZeta (1/2 + Complex.I*t) = 0 →
      ‖angFT (fun x => (cut d T x : ℂ)) t‖ ≤ C * exp (-a*T) / (1+|t|) := by
  obtain ⟨K, hK, b⟩ := tail_bound a ha
  refine ⟨|d| * K * (∫ x : ℝ, exp (-|x|)), mul_nonneg (by positivity)
    (integral_nonneg (fun _ => (exp_pos _).le)), fun T hT t ht => ?_⟩
  obtain ⟨hi, hb⟩ := ft_bound (tail_smooth T)
    (ThetaAux.integrable_exp_neg_abs.const_mul _) (b T hT)
  have e : (fun x => (cut d T x : ℂ)) =
      fun x => (d : ℂ) • ((thetaB x : ℂ) - tail T x) := by
    ext x : 1
    simp only [cut, tail, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]
    ring
  have ti : Integrable (fun x => (thetaB x : ℂ)) := integrable_thetaB.ofReal
  rw [e, angFT_const_smul, angFT_sub ti hi,
    (thetaB_zero_iff t).mpr ht, zero_sub, norm_smul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, le_div_iff₀ (by positivity), mul_assoc, mul_comm _ (1 + |t|)]
  refine (mul_le_mul_of_nonneg_left (hb t) (abs_nonneg d)).trans_eq ?_
  rw [integral_const_mul]
  ring

private lemma eventual_bound (a b C : ℝ) (h : a < 2*b) :
    ∀ᶠ T in atTop, C * (exp (-b*T))^2 ≤ exp (-a*T) := by
  filter_upwards [eventually_ge_atTop (C / (2*b-a))] with T hT
  have hC : C ≤ exp ((2*b-a)*T) := by
    rw [div_le_iff₀ (by linarith)] at hT
    linarith [add_one_le_exp ((2*b-a)*T)]
  refine (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans_eq ?_
  rw [sq, ← exp_add, ← exp_add]
  ring_nf

lemma cut_tiny {S : Set Nat.Primes} {μ : Measure ℝ} (hμ : ScalarSpectrum S μ) (d a : ℝ) :
    ∀ᶠ T in atTop,
      ENNReal.ofReal (1 / (4 * π)) *
        (∫⁻ t, ENNReal.ofReal (‖angFT (fun x => (cut d T x : ℂ)) t‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (exp (-a*T)) := by
  let b := |a| + 1
  obtain ⟨C, hC, bound⟩ := cut_ft_bound d b (by unfold b; positivity)
  let g (t : ℝ) := 1 / (1 + |t|)^2
  have gn t : 0 ≤ g t := by unfold g; positivity
  have gi : Integrable g μ := by
    have e := hμ.growth.integrable_neg_rpow_log (by norm_num : (1:ℝ) < 2)
    refine e.congr (Eventually.of_forall fun t => ?_)
    simp only [g]
    rw [rpow_neg (by positivity), rpow_ofNat, one_div]
  filter_upwards [eventually_ge_atTop 1, eventual_bound a b
    (1 / (4 * π) * C^2 * ∫ t, g t ∂μ)
    (by unfold b; linarith [le_abs_self a, abs_nonneg a])] with T hT h
  let K := (C * exp (-b*T))^2
  have bint :
      (∫⁻ t, ENNReal.ofReal (‖angFT (fun x => (cut d T x : ℂ)) t‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (∫ t, K * g t ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (gi.const_mul K)
      (Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (gn t))]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.support_mem_ae] with t ht
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _)
      (bound _ hT t (hμ.zeros t ht)) 2).trans_eq (by rw [div_pow]; simp [K, g, div_eq_mul_inv]))
  apply (mul_le_mul_right bint _).trans
  rw [← ENNReal.ofReal_mul (by positivity), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by unfold K; ring)) h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaCutoff
