module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelDefs
public import OAI.Analysis.Langlands.LaplaceDecay
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import OAI.Analysis.Langlands.AngularFourierInversion
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.InvertsTest
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Completing a spectral formula from positive times
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open MeasureTheory Function Filter
open scoped ENNReal NNReal ComplexConjugate

/-! ## Cutting a linear zero -/

section

namespace OriginCut

open scoped ContDiff Topology

variable {f φ : ℝ → ℂ}

/-- Error near zero. -/
def error (f φ : ℝ → ℂ) (r x : ℝ) := f x * φ (r*x)

lemma smooth (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ φ) (r) :
    ContDiff ℝ ∞ (error f φ r) :=
  hf.mul (hd.comp (by fun_prop))

lemma compact (hc : HasCompactSupport f) (r) : HasCompactSupport (error f φ r) :=
  hc.mul_right

private lemma step (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (by simpa)

private lemma diff (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

private lemma deriv_error (hf : ContDiff ℝ ∞ f) (hd : ContDiff ℝ ∞ φ) (r) :
    deriv (error f φ r) = error (deriv f) φ r + r • error f (deriv φ) r := by
  funext x
  have hu : ContDiff ℝ ∞ (fun x ↦ φ (r*x)) := hd.comp (by fun_prop)
  rw [show error f φ r = f * (fun x ↦ φ (r*x)) from rfl,
    deriv_mul (diff hf x) (diff hu x), deriv_comp_mul_left, mul_smul_comm]
  rfl

variable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
  (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)

include hf hc hd

private lemma int (r) : Integrable (error f φ r) :=
  (smooth hf hd r).continuous.integrable_of_hasCompactSupport (compact hc r)

private lemma recur {r} (hr : 0 < r) (t) :
    |t| * ‖angFT (error f φ r) t‖ ≤
      ‖angFT (error (deriv f) φ r) t‖ + r * ‖angFT (error f (deriv φ) r) t‖ := by
  have h := smooth hf hd r
  rw [show |t| = ‖-(Complex.I * t)‖ by simp, ← norm_smul,
    ← angFT_deriv (diff h) (int hf hc hd r)
      ((step h).continuous.integrable_of_hasCompactSupport (compact hc r).deriv),
    deriv_error hf hd r]
  rw [show error (deriv f) φ r + r • error f (deriv φ) r =
      fun x ↦ error (deriv f) φ r x + (r : ℂ) * error f (deriv φ) r x by
        ext; simp [Complex.real_smul],
    angFT_add (int (step hf) hc.deriv hd r) ((int hf hc (step hd) r).const_mul _),
    angFT_const_mul]
  exact (norm_add_le ..).trans (by simp [abs_of_pos hr])

include hk

private lemma bound {b : ℝ → ℝ} (hb : Continuous b)
    {r d : ℝ} (hr : 0 < r) (dn : 0 ≤ d)
    (le : ∀ x, d * ‖f (r⁻¹*x)‖ ≤ b x) (t) :
    d * (r * ‖angFT (error f φ r) t‖) ≤ ∫ x, b x * ‖φ x‖ := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_angFT_le _ _) hr.le) dn).trans ?_
  have e := Measure.integral_comp_mul_left (fun x ↦ ‖error f φ r x‖) r⁻¹
  rw [inv_inv, abs_of_pos hr, smul_eq_mul] at e
  rw [← e, ← integral_const_mul]
  exact integral_mono
    (((integrable_comp_mul_left_iff _ (inv_ne_zero hr.ne')).mpr
      (int hf hc hd r).norm).const_mul d)
    ((hb.mul hd.continuous.norm).integrable_of_hasCompactSupport hk.norm.mul_left)
    (fun x ↦ by
      dsimp [error]
      rw [norm_mul, ← mul_assoc, mul_inv_cancel_left₀ hr.ne']
      exact mul_le_mul_of_nonneg_right (le x) (norm_nonneg _))

private lemma low :
    ∃ C, ∀ r : ℝ, 0 < r → ∀ t, r * ‖angFT (error f φ r) t‖ ≤ C := by
  obtain ⟨a,ha⟩ := hc.exists_bound_of_continuous hf.continuous
  exact ⟨_, fun r hr t ↦ (one_mul _).symm.le.trans
    (bound hf hc hd hk continuous_const hr zero_le_one
      (fun _ ↦ (one_mul _).le.trans (ha _)) t)⟩

private lemma low_zero (hz : f 0 = 0) :
    ∃ C, ∀ r : ℝ, 0 < r → ∀ t, r * (r * ‖angFT (error f φ r) t‖) ≤ C := by
  obtain ⟨a,ha⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨_, fun r hr t ↦ bound hf hc hd hk (b := fun x ↦ a * |x|) (by fun_prop)
    hr hr.le (fun x ↦ ?_) t⟩
  have h := ha.dist_le_mul (r⁻¹*x) 0
  rw [hz, dist_zero_right, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hr,
    mul_left_comm] at h
  exact (le_inv_mul_iff₀ hr).mp h

private lemma high (hz : f 0 = 0) :
    ∃ C, ∀ r : ℝ, 1 ≤ r → ∀ t, (1+t^2) * ‖angFT (error f φ r) t‖ ≤ C := by
  obtain ⟨a,ha⟩ := low hf hc hd hk
  obtain ⟨b,hb⟩ := low (step (step hf)) hc.deriv.deriv hd hk
  obtain ⟨c,hc'⟩ := low (step hf) hc.deriv (step hd) hk.deriv
  obtain ⟨d,hd'⟩ := low_zero hf hc (step (step hd)) hk.deriv.deriv hz
  refine ⟨a+((b+c)+(c+d)), fun r hr t ↦ ?_⟩

  have pos := zero_lt_one.trans_le hr
  specialize hc' r pos t
  rw [add_mul,one_mul,← sq_abs, sq, mul_assoc]
  refine add_le_add ((le_mul_of_one_le_left (norm_nonneg _) hr).trans (ha r pos t))
    ((mul_le_mul_of_nonneg_left (recur hf hc hd pos t) (abs_nonneg t)).trans ?_)
  rw [mul_add,mul_left_comm _ r]
  refine add_le_add ((recur (step hf) hc.deriv hd pos t).trans (add_le_add
    ((le_mul_of_one_le_left (norm_nonneg _) hr).trans (hb r pos t)) hc'))
    ((mul_le_mul_of_nonneg_left (recur hf hc (step hd) pos t) pos.le).trans ?_)
  rw [mul_add]
  exact add_le_add hc' (hd' r pos t)

lemma integral_limit (hz : f 0 = 0) {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw : Measurable w) (hi : Integrable (fun t ↦ (1+t^2)⁻¹ * |w t|) μ) :
    Tendsto (fun r ↦ ∫ t, angFT (error f φ r) t * w t ∂μ) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := high hf hc hd hk hz
  obtain ⟨a,ha⟩ := low hf hc hd hk
  rw [show 0 = ∫ _t, (0:ℂ) ∂μ by simp]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (hi.const_mul C)
  · refine .of_forall fun t ↦ ?_
    have : Tendsto (fun r ↦ angFT (error f φ r) t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r ↦ a/r) _ _)
      filter_upwards [eventually_gt_atTop 0] with r hr
      exact (le_div_iff₀' hr).mpr (ha r hr t)
    simpa using this.mul_const (w t : ℂ)
  · exact .of_forall fun _ ↦ (continuous_angFT _).aestronglyMeasurable.mul
      hw.complex_ofReal.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with r hr
    refine .of_forall fun t ↦ ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity)).mpr (hC r hr t)) (abs_nonneg _)

end OriginCut

end

/-! ## Completing a spectral formula from positive times -/

section

open scoped ContDiff Real Topology

/-- A candidate density filling the prime formula on positive times. The two measures
only need to integrate `1/(1+t^2)`; for convenience we ask for the implied integrability
of test functions as well. -/
structure FillsPositive (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ)
    (M : Measure ℝ) (u : ℝ → ℝ) : Prop where
  measurable : Measurable u
  measure : Integrable (fun t ↦ (1+t^2)⁻¹) M
  density : Integrable (fun t ↦ (1+t^2)⁻¹ * |u t|)
  test {f : ℝ → ℂ} : ContDiff ℝ ∞ f → HasCompactSupport f →
    Integrable (angFT f) M ∧ Integrable (fun t ↦ angFT f t * u t)
  eq {f : ℝ → ℂ} : ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ {δ : ℝ}, 0 < δ → (∀ x ≤ δ, f x = 0) →
    (∫ t, angFT f t ∂M) - (∫ t, angFT f t * u t) =
      2 * π * timeKernel S a b f

namespace FillsPositive

variable {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ}
  {M : Measure ℝ} {u : ℝ → ℝ} {f g : ℝ → ℂ}
variable (h : FillsPositive S a b M u)

/-- Local error. -/
def error (_h : FillsPositive S a b M u) (f : ℝ → ℂ) :=
  (∫ t, angFT f t ∂M) - (∫ t, angFT f t * u t) - 2 * π * timeKernel S a b f

private lemma sub (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) :
    h.error (fun x ↦ f x - g x) = h.error f - h.error g := by
  obtain ⟨if₁,if₂⟩ := h.test hf hc
  obtain ⟨ig₁,ig₂⟩ := h.test hg hd
  unfold error
  simp_rw [angFT_sub (hf.continuous.integrable_of_hasCompactSupport hc)
    (hg.continuous.integrable_of_hasCompactSupport hd), sub_mul]
  rw [integral_sub if₁ ig₁,integral_sub if₂ ig₂,timeKernel_sub _ _ _ hf.continuous hc hg.continuous hd]
  ring

private lemma scale (c : ℂ) : h.error (fun x ↦ c * f x) = c * h.error f := by
  unfold error
  simp_rw [angFT_const_mul,timeKernel_const_mul,mul_assoc c,integral_const_mul]
  ring

private lemma flip : h.error (fun x ↦ conj (f (-x))) = conj (h.error f) := by
  simp [map_ofNat,error,angFT_conj,angFT_comp_neg,timeKernel_reflect, ← integral_conj]

private lemma off (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {δ : ℝ} (hp : 0 < δ) (hz : ∀ x, |x| ≤ δ → f x = 0) : h.error f = 0 := by
  let g (x) := f x * Real.smoothTransition (x/δ)
  have hg : ContDiff ℝ ∞ g :=
    hf.mul (Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (by fun_prop)))
  have hd : HasCompactSupport g := hc.mul_right
  have pos : h.error g = 0 := by
    apply sub_eq_zero.mpr (h.eq hg hd hp ?_)
    intro x hx
    rcases le_total x 0 with hx'|hx'
    · simp [g,Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hx' hp.le)]
    · exact mul_eq_zero_of_left (hz x (by simpa [abs_of_nonneg hx'])) _
  suffices h.error (fun x ↦ conj (f (-x) - g (-x))) = 0 by
    rw [h.flip (f := fun x ↦ f x - g x), h.sub hf hc hg hd,pos] at this
    simpa using this
  apply sub_eq_zero.mpr (h.eq (f := fun x ↦ conj (f (-x)-g (-x)))
    (Complex.conjCLE.contDiff.comp ((hf.sub hg).comp contDiff_id.neg))
    (((hc.sub hd).comp_homeomorph (Homeomorph.neg ℝ)).comp_left (g := conj) (map_zero _))
    hp ?_)
  intro x hx
  rcases le_total δ (-x) with hx'|hx'
  · simp [g,Real.smoothTransition.one_of_one_le ((one_le_div hp).mpr hx')]
  · simp [g,hz (-x) (abs_le.mpr ⟨by linarith,hx'⟩)]

private def bump (x : ℝ) : ℂ := Real.smoothTransition (2-x^2)

private lemma smooth : ContDiff ℝ ∞ bump :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma bump_small {x} (hx : |x| ≤ 1) : bump x = 1 := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  rw [bump,Real.smoothTransition.one_of_one_le (by nlinarith),Complex.ofReal_one]

private lemma bump_large {x} (hx : 2 < |x|) : bump x = 0 := by
  rw [bump,Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x]),Complex.ofReal_zero]

private lemma compact : HasCompactSupport bump :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hx ↦ abs_le.mp (le_of_not_gt (fun h ↦ hx (bump_large h))))

private lemma origin (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hz : f 0 = 0) :
    h.error f = 0 := by
  let e := OriginCut.error f bump
  have lk : Tendsto (fun r ↦ timeKernel S a b (e r)) atTop (𝓝 0) := by
    obtain ⟨C,hC,bd⟩ := timeKernel_bound S a b hc
    rw [Metric.tendsto_nhds]
    intro ε hε
    let d := ε/2/C
    have dp : 0 < d := by unfold d; positivity
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuous.continuousAt (x := 0)) d dp
    filter_upwards [eventually_gt_atTop (2/δ)] with r hr
    have rp := lt_trans (by positivity) hr
    rw [dist_zero_right]
    refine (bd (M := d) (fun x hx ↦ subset_closure (show x ∈ support f from
      fun h ↦ hx (mul_eq_zero_of_left h _))) (fun x ↦ ?_)).trans_lt ?_
    swap
    · unfold d; rw [mul_div_cancel₀ _ hC.ne']; linarith
    · change ‖f x * bump (r*x)‖ ≤ d
      by_cases h : 2 < |r*x|
      · simpa [bump_large h] using dp.le
      rw [abs_mul,abs_of_pos rp] at h
      have fx : ‖f x‖ < d := by
        simpa [hz] using hd (x := x) (by
          rw [Real.dist_eq, sub_zero]
          exact lt_of_mul_lt_mul_left ((not_lt.mp h).trans_lt ((div_lt_iff₀ hδ).mp hr)) rp.le)
      rw [norm_mul,bump,Complex.norm_real,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]

      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)).trans fx.le
  have lm : Tendsto (fun r ↦ ∫ t, angFT (e r) t ∂M) atTop (𝓝 0) := by
    simpa using OriginCut.integral_limit hf hc smooth compact hz
      (w := fun _ ↦ 1) (μ := M) measurable_const (by simpa using h.measure)
  have lu := OriginCut.integral_limit hf hc smooth compact hz h.measurable h.density
  have lim : Tendsto (fun r ↦ h.error (e r)) atTop (𝓝 0) := by
    simpa [error] using (lm.sub lu).sub (lk.const_mul (2*π:ℂ))
  refine tendsto_nhds_unique tendsto_const_nhds (lim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  have he := OriginCut.smooth hf smooth r
  have hce : HasCompactSupport (e r) := OriginCut.compact hc r
  symm
  rw [← sub_eq_zero, ← h.sub hf hc he hce]
  refine h.off (hf.sub he) (hc.sub hce) (one_div_pos.mpr hr) (fun x hx ↦ ?_)
  change f x - f x * bump (r*x) = 0
  rw [bump_small (by rw [abs_mul,abs_of_pos hr]; exact (le_div_iff₀' hr).mp hx),
    mul_one,sub_self]

include h in
lemma completion : ∃ c : ℝ, RepresentsKernel S a b M (fun t ↦ c + u t) := by
  have real : ((h.error bump).re : ℂ) = h.error bump := by
    refine Complex.conj_eq_iff_re.mp ?_
    rw [← h.flip]
    congr 1; funext x; simp [bump]
  refine ⟨(h.error bump).re / (2*π), fun f hf hc ↦ ?_⟩
  have loc : h.error f = f 0 * h.error bump := by
    let g (x) := f 0 * bump x
    have hg : ContDiff ℝ ∞ g := contDiff_const.mul smooth
    have hd : HasCompactSupport g := compact.mul_left
    rw [← sub_eq_zero, ← h.scale, ← h.sub hf hc hg hd]
    exact h.origin (hf.sub hg) (hc.sub hd) (by simp [g,bump_small (x := 0) (by simp)])
  obtain ⟨fi,fe⟩ := (inverts_test hf hc).zero
  simp_rw [Complex.ofReal_add,mul_add]
  rw [integral_add (fi.mul_const _) (h.test hf hc).2,integral_mul_const, fe]
  push_cast
  rw [real,mul_comm _ (f 0),mul_assoc,mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]),← loc]
  unfold error
  ring

end FillsPositive

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections
