module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Crest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Psi
import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

open scoped ComplexConjugate

def phi (z : ℂ) := logDeriv Gamma (1+z) - Real.log (2*π)

theorem phi_conj (z : ℂ) : phi (conj z) = conj (phi z) := by
  have hs : conj ∘ Gamma ∘ conj = Gamma := by funext; simp [Gamma_conj]
  have hd := congrFun (deriv_conj_conj (f := Gamma)) (conj (1+z))
  rw [hs] at hd
  rw [phi, phi, logDeriv_apply, logDeriv_apply,
    show 1+conj z = conj (1+z) by simp, Gamma_conj, hd]
  simp

theorem phi_gamma (v : ℝ) :
    phi (I*v) + phi (-(I*v)) = gamma v := by
  rw [show -(I*v) = conj (I*v) by simp, phi_conj, add_conj]
  simp [phi, gamma]

theorem phi_strip {z : ℂ} (hz : -(1/2) ≤ z.re) : DifferentiableAt ℂ phi z := by
  have hd := digamma_analytic (show 0 < (1+z).re by simp; linarith)
  exact (hd.differentiableAt.comp z (differentiableAt_id.const_add 1)).sub_const _

theorem phi_log {z : ℂ} (hz : z.re ∈ Icc (-(1/2)) 2) :
    ‖phi z - Real.log (20+|z.im|)‖ ≤ 13 := by
  have he : 2.7 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hr : 1/2 ≤ (1+z).re := by simp; linarith [hz.1]
  have hr' : 0 < (1+z).re := by linarith
  have hlow := hr.trans (re_le_norm _)
  have hi : |z.im| ≤ ‖1+z‖ := by simpa using abs_im_le_norm (1+z)
  have hpos : 0 < ‖1+z‖ := by linarith
  have hle : ‖1+z‖ ≤ 20+|z.im| := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos hr']; simp; linarith [hz.2]
  have hl : |Real.log ‖1+z‖ - Real.log (20+|z.im|)| ≤ 4 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpos hle)),
      ← Real.log_div (by positivity) hpos.ne',
      Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hpos]
    have he4 := pow_le_pow_left₀ (by norm_num) he 4
    rw [← Real.exp_nat_mul] at he4; norm_num at he4
    nlinarith
  have hp : ‖(Real.log (2*π) : ℂ)‖ ≤ 3 := by
    rw [norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])),
      Real.log_le_iff_le_exp (by positivity)]
    have he3 := pow_le_pow_left₀ (by norm_num) he 3
    rw [← Real.exp_nat_mul] at he3; norm_num at he3
    linarith [Real.pi_le_four]
  rw [phi, sub_right_comm]
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le_norm_sub_add_norm_sub _
    (log (1+z)) _) hp).trans ?_)
  suffices ‖log (1+z)-Real.log (20+|z.im|)‖ ≤ 8 by
    have hu := (stirling hr').trans (inv_anti₀ (by norm_num) hr)
    linarith
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simpa [log_re, log_im] using (add_le_add hl ((abs_arg_le_pi (1+z)).trans Real.pi_le_four)).trans
    (by norm_num : (4:ℝ)+4 ≤ 8)

theorem phi_norm {z : ℂ} (hz : z.re ∈ Icc (-(1/2)) 2) :
    ‖phi z‖ ≤ 32 + |z.im| := by
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add_left (phi_log hz) _).trans ?_)
  rw [norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg z.im]))]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 20 + |z.im|)]

theorem gamma_lower (v : ℝ) : -100 ≤ gamma v := by
  have hm := (abs_re_le_norm _).trans (phi_log (z := I*v) (by norm_num))
  simp [phi] at hm
  unfold gamma
  linarith [(abs_le.mp hm).1, Real.log_nonneg (by linarith [abs_nonneg v] : 1 ≤ 20 + |v|)]

open BSD.P1
open BSD.Sonar.Line hiding re one_le

variable {φ : ℝ → ℂ}

def half (φ : ℝ → ℂ) (z : ℂ) := phi z * laplace φ z

private theorem major {v C : ℝ} {z w : ℂ} (hz : z.re ∈ uIcc 1 0) (hi : |z.im| = |v|)
    (hw : ‖w‖ ≤ C/(1+|v|)^3) :
    ‖phi z * w‖ ≤ 32 * C / (1+|v|)^2 := by
  rw [uIcc_of_ge zero_le_one] at hz
  rw [norm_mul]
  have h : ‖phi z‖ ≤ 32 * (1+|v|) :=
    (phi_norm ⟨by linarith [hz.1],by linarith [hz.2]⟩).trans (by linarith [abs_nonneg v])
  exact (mul_le_mul h hw (by positivity) (by positivity)).trans_eq (by field_simp)

private theorem int_sq (C : ℝ) : Integrable (fun v : ℝ => C / (1+|v|)^2) := by
  simpa [div_eq_mul_inv, Real.rpow_neg] using!
    (integrable_one_add_norm (r := 2) (by simp)).const_mul C

namespace Short

theorem drift (h : Short φ) :
    Integrable (fun v : ℝ => half φ (I*v)) ∧
    Integrates φ phi ((∫ v : ℝ, half φ (I*v)) / (2*π)) := by
  obtain ⟨C,hC,hb⟩ := h.strip 3
  have bound (x : ℝ) (hx : x ∈ uIcc 1 0) (v : ℝ) :
      ‖half φ (x+I*v)‖ ≤ 32*C/(1+|v|)^2 := by
    refine major (by simpa using hx) (by simp) ?_
    rw [uIcc_of_ge zero_le_one] at hx
    simpa using hb (x+I*v) (by simpa [abs_of_nonneg hx.1] using hx.2)
  have diff (z : ℂ) (hz : z.re ∈ uIcc 1 0) : DifferentiableAt ℂ (half φ) z := by
    rw [uIcc_of_ge zero_le_one] at hz
    exact (phi_strip (by linarith [hz.1])).mul
      (analyticAt_laplace (.of_forall h.test.laplace)).differentiableAt
  have hi (x : ℝ) (hx : x ∈ uIcc 1 0) : Integrable (fun v : ℝ => half φ (x+I*v)) := by
    refine (int_sq _).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall (bound x hx))
    exact continuous_iff_continuousAt.mpr fun _ =>
      (diff _ (by simpa using hx)).continuousAt.comp (f := fun v : ℝ => x+I*v) (by fun_prop)
  have hi0 := hi _ right_mem_uIcc
  have hi1 := hi _ left_mem_uIcc
  have e : (∫ v : ℝ, half φ ((1:ℝ)+I*v)) = ∫ v : ℝ, half φ ((0:ℝ)+I*v) := by
    refine vertical_shift (fun z hz => (diff z hz).differentiableWithinAt) hi1 hi0 (fun ε he => ?_)
    refine ⟨32*C/ε, fun x hx y hy => (bound x hx y).trans ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ he, mul_comm _ ε] at hy
    refine hy.trans ?_
    gcongr
    nlinarith [abs_nonneg y]
  refine ⟨by simpa using hi0, ?_, ?_⟩
  · simpa only [half,Z,H,ofReal_one,mul_div_assoc] using hi1.div_const (2*π)
  · simp only [H, ← mul_div_assoc, integral_div]
    congr 1
    simpa [Z,half] using e

theorem both (h : Short φ) :
    Integrable (fun v : ℝ => gamma v * laplace φ (I*v)) ∧
    (∫ v : ℝ, half φ (I*v)) + (∫ v : ℝ, half (fun t => φ (-t)) (I*v)) =
      (∫ v : ℝ, gamma v * laplace φ (I*v)) := by
  have e (v : ℝ) : gamma v * laplace φ (I*v) =
      half φ (I*v) + half (fun t => φ (-t)) (I*(-v:ℝ)) := by
    simp [half,laplace_reflect, ← add_mul,phi_gamma]
  simp_rw [e]
  refine ⟨h.drift.1.add h.flip.drift.1.comp_neg, ?_⟩
  rw [integral_add h.drift.1 h.flip.drift.1.comp_neg,
    integral_neg_eq_self (fun v : ℝ => half _ (I*v))]

end Short

theorem Fine.gamma_limit (h : Fine φ) :
    Integrable (fun v : ℝ => gamma v * laplace φ (I*v)) ∧
    Tendsto (fun T => ∫ v : ℝ, gamma v * laplace (clip φ T) (I*v)) atTop
      (𝓝 (∫ v : ℝ, gamma v * laplace φ (I*v))) := by
  obtain ⟨C,-,hb⟩ := h.rapid 3
  have hmeas (T) := (h.short T).both.1.aestronglyMeasurable
  have hl (v) := (h.limit v).const_mul (gamma v : ℂ)
  have bound (T v) : ‖gamma v * laplace (clip φ T) (I*v)‖ ≤ (32*C+32*C) / (1+|v|)^2 := by
    rw [← phi_gamma, add_mul, add_div]
    exact (norm_add_le ..).trans (add_le_add
      (major (by simp) (by simp) (hb T v))
      (major (by simp) (by simp) (hb T v)))
  constructor
  · exact (int_sq _).mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas (.of_forall hl))
      (.of_forall fun v => le_of_tendsto' (hl v).norm (fun T => bound T v))
  · exact tendsto_integral_filter_of_dominated_convergence _ (.of_forall hmeas)
      (.of_forall fun T => .of_forall (bound T)) (int_sq _) (.of_forall hl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
