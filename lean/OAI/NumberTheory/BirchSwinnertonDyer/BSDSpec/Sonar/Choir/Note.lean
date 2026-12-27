module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Pitch
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace

/-!
# Band limit

* Every profile has a positive amount of its energy in `[-1,1]`
  (not uniformly over profiles). This lets us normalize with an
  absolute cutoff on `D`.
* Profiles exist.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

def rad (f : ℝ) := (2 * Real.pi) * f

def edge : ℝ := (1/16) / (2 * Real.pi)

theorem rad_le_iff (f : ℝ) : |rad f| ≤ 1/16 ↔ |f| ≤ edge := by
  have h : 0 < 2*Real.pi := by positivity
  rw [rad, edge, abs_mul, abs_of_pos h, le_div_iff₀' h]

open scoped SchwartzMap FourierTransform

private theorem four (p : 𝓢(ℝ, ℂ)) (f : ℝ) : 𝓕 p f =
    ∫ t : ℝ, Complex.exp (-Complex.I * t * (rad f)) * p t := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall (fun t => ?_))
  simp only [smul_eq_mul, rad]
  push_cast
  ring_nf

private theorem inv (g : 𝓢(ℝ, ℂ)) (t : ℝ) : 𝓕⁻ g t =
    ∫ f : ℝ, Complex.exp ((Complex.I * rad f) * t) * g f := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall (fun f => ?_))
  simp only [smul_eq_mul, rad]
  push_cast
  ring_nf

/-- Fourier representation with amplitude `g`, in ordinary (nonangular) frequency. -/
theorem Profile.representation (P : Profile) :
    ∃ g : ℝ → ℂ, Continuous g ∧ Integrable g ∧ (∀ f, edge < |f| → g f = 0) ∧
      ∀ t : ℝ, (P.p t : ℂ) = ∫ f : ℝ, Complex.exp ((Complex.I * rad f) * t) * g f := by
  let p : 𝓢(ℝ, ℂ) := P.p.postcompCLM Complex.ofRealCLM
  refine ⟨(𝓕 p : 𝓢(ℝ, ℂ)), (𝓕 p).continuous, (𝓕 p).integrable, ?_, ?_⟩
  · intro f hf
    rw [four]
    exact P.band _ (by rwa [← not_le, rad_le_iff, not_le])
  · intro t
    rw [← inv, FourierTransform.fourierInv_fourier_eq]
    rfl

theorem compact_of_zero {E : Type*} [Zero E] {g : ℝ → E} {r : ℝ}
    (h : ∀ x, r < |x| → g x = 0) : HasCompactSupport g :=
  .of_support_subset_isCompact (K := Icc (-r) r) isCompact_Icc
    fun x hx => abs_le.mp (not_lt.mp (fun hlt => hx (h x hlt)))

open BSD.P1 in
private theorem analytic (P : Profile) :
    AnalyticOnNhd ℝ (fun t => (P.p t : ℂ)) univ := by
  obtain ⟨g, cg, -, supp, repr⟩ := P.representation
  have an (z : ℂ) : AnalyticAt ℂ (laplace g) z :=
    analyticAt_laplace (.of_forall fun w =>
      ((show Continuous (fun x : ℝ => Complex.exp (w*x)) by fun_prop).mul cg
      ).integrable_of_hasCompactSupport (compact_of_zero supp).mul_left)
  let a := Complex.I * ↑(2 * Real.pi)
  have eq : (fun t => (P.p t : ℂ)) = fun t : ℝ => laplace g (a*t) := by
    ext t : 1
    rw [repr, laplace]
    simp_rw [show ∀ f : ℝ, Complex.I * ↑(rad f) * t = a * (t : ℂ) * f from fun f => by
      dsimp [rad, a]; push_cast; ring]
  rw [eq]
  intro t _
  have at' : AnalyticAt ℝ (fun t : ℝ => a*t) t :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt _)
  exact (an _).restrictScalars.comp at'

theorem Profile.energy_pos (P : Profile) : 0 < ∫ t in (-1)..1, P.p t ^ 2 := by
  refine intervalIntegral.integral_pos (by norm_num)
    (P.p.continuous.pow 2).continuousOn (fun t _ => sq_nonneg _) ?_
  by_contra! hz
  have local_zero : (fun t => (P.p t : ℂ)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with t ht
    have : P.p t = 0 := by nlinarith [hz t ht]
    simp [this]
  have h := (analytic P).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ _) local_zero
  have h' (t) : P.p t = 0 := by simpa using h (mem_univ t)
  simpa [h'] using P.p_norm

section construction

private theorem mollifier (r : ℝ) (hr : 0 < r) :
    ∃ g : 𝓢(ℝ, ℝ), Function.Even g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x) = 1 ∧
      ∀ x, r < |x| → g x = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r/2, r, by positivity, by linarith⟩
  let g : 𝓢(ℝ, ℝ) := (b.hasCompactSupport_normed (μ := volume)).toSchwartzMap b.contDiff_normed
  refine ⟨g, b.normed_neg, b.nonneg_normed, b.integral_normed, fun x hx => ?_⟩
  change b.normed _ x = _
  rw [b.normed_def, b.zero_of_le_dist, zero_div]
  simpa [b] using hx.le

open scoped ComplexConjugate

private theorem inv_even (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g) :
    Function.Even (𝓕⁻ g : 𝓢(ℝ, ℂ)) := by
  intro t
  rw [inv, inv, ← integral_neg_eq_self]
  simp only [rad, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg, hg _]

private theorem inv_conj (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, conj (g t) = g t) (t : ℝ) :
    conj (𝓕⁻ g t) = 𝓕⁻ g (-t) := by
  rw [inv, inv, ← integral_conj]
  simp only [map_mul, ← Complex.exp_conj, hg, Complex.conj_ofReal, Complex.conj_I,
    neg_mul, Complex.ofReal_neg, mul_neg]

private theorem banded :
    ∃ p : 𝓢(ℝ, ℝ), Function.Even p ∧ p 0 = 1 ∧
      ∀ ξ : ℝ, 1/16 < |ξ| → ∫ t : ℝ, Complex.exp (-Complex.I * t * ξ) * p t = 0 := by
  obtain ⟨g', he, -, hi, hs⟩ := mollifier edge (by unfold edge; positivity)
  let g : 𝓢(ℝ, ℂ) := g'.postcompCLM Complex.ofRealCLM
  let p : 𝓢(ℝ, ℝ) := (𝓕⁻ g : 𝓢(ℝ, ℂ)).postcompCLM Complex.reCLM
  have ev := inv_even g (fun t => congrArg Complex.ofReal (he t))
  have lift (t) : (p t : ℂ) = 𝓕⁻ g t :=
    Complex.conj_eq_iff_re.mp ((inv_conj g (fun _ => Complex.conj_ofReal _) t).trans (ev t))
  refine ⟨p, fun t => congrArg Complex.re (ev t), ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [lift, inv]
    simp [g, integral_complex_ofReal, hi]
  · intro ξ hξ
    obtain ⟨f,rfl⟩ : ∃ f, rad f = ξ :=
      ⟨ξ/(2*Real.pi), mul_div_cancel₀ ξ (by positivity)⟩
    simp_rw [lift]
    rw [← four, FourierTransform.fourier_fourierInv_eq]
    rw [← not_le, rad_le_iff, not_le] at hξ
    change (g' f : ℂ) = _
    rw [hs _ hξ, Complex.ofReal_zero]

theorem profile_nonempty : Nonempty Profile := by
  obtain ⟨g, ge, gn, gi, gs⟩ := mollifier 1 one_pos
  obtain ⟨p, pe, p0, pf⟩ := banded
  let c := (Real.sqrt (∫ t, p t ^ 2))⁻¹
  refine ⟨⟨c • p, fun t => ?_, ?_, ?_, g, ge, g.smooth', gn, gi, gs⟩⟩
  · simp [pe t]
  · simp_rw [smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
    have h : 0 < ∫ t, p t ^ 2 :=
      integral_pos_of_integrable_nonneg_nonzero (p.continuous.pow 2)
        (p.memLp 2).integrable_sq (fun _ => sq_nonneg _) (x := 0) (by simp [p0])
    rw [show c^2 = _ from inv_pow _ 2, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  · intro ξ hξ
    simp_rw [smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_left_comm _ (c : ℂ)]
    rw [integral_const_mul, pf _ hξ, mul_zero]

end construction

/-- Testing against the band-limited function uses only frequencies `|ξ| ≤ 1/16`
(in angular frequency, before scaling by `w`), with operator norm depending
only on the profile. Applied with `h` an exponential times the window `V`. -/
theorem Profile.band_test (P : Profile) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : ℝ) (h : ℝ → ℂ), Integrable h → ∀ M : ℝ, (∀ ξ : ℝ, |ξ| ≤ 1/16 →
        ‖∫ t : ℝ, Complex.exp ((Complex.I * ξ) * ↑(w*t : ℝ)) * h t‖ ≤ M) →
        ‖∫ t : ℝ, (P.p (w*t) : ℂ) * h t‖ ≤ M*C := by
  obtain ⟨g, -, hg, supp, repr⟩ := P.representation
  refine ⟨∫ f, ‖g f‖, integral_nonneg (fun _ => norm_nonneg _),
    fun w h ih M hm => ?_⟩
  let e (t f : ℝ) := Complex.exp ((Complex.I * rad f) * ↑(w*t : ℝ))
  have re (t : ℝ) : (P.p (w*t) : ℂ) * h t = ∫ f, e t f * (h t * g f) := by
    rw [repr, ← integral_mul_const]
    simp_rw [e, mul_assoc, mul_comm (g _) (h _)]
  simp_rw [re]
  have hi : Integrable (Function.uncurry fun t f => e t f * (h t * g f)) (volume.prod volume) :=
    (ih.mul_prod hg).bdd_mul (f := fun z : ℝ × ℝ => e z.1 z.2) (c := 1)
      (by unfold e rad; fun_prop)
      (.of_forall (fun _ => by simp [e, Complex.norm_exp]))
  rw [integral_integral_swap hi, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul M) (.of_forall (fun f => ?_))
  simp only [← mul_assoc, integral_mul_const, norm_mul]
  rcases le_or_gt |f| edge with hf | hf
  · exact mul_le_mul_of_nonneg_right (hm _ ((rad_le_iff f).mpr hf)) (norm_nonneg _)
  · simp [supp f hf]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
