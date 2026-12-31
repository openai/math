module

public import OAI.Analysis.Langlands.PointSupport
public import OAI.Analysis.Langlands.AngularSchwartzTransform
public import OAI.Analysis.Langlands.LaplaceDecay

/-!
# Point support and polynomial density
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real SchwartzMap Distributions

namespace OAI.Analysis.Langlands

open Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]


def iterDerivSchwartz (n : ℕ) : 𝓢(ℝ, E) →L[ℂ] 𝓢(ℝ, E) :=
  (SchwartzMap.derivCLM ℂ E) ^ n

@[simp] lemma coe_iterDerivSchwartz (n : ℕ) (f : 𝓢(ℝ, E)) :
    ⇑(iterDerivSchwartz n f) = iteratedDeriv n f := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ← ih, iterDerivSchwartz, pow_succ']
    rfl

lemma angFT_iteratedDeriv_schwartz (n : ℕ) (f : 𝓢(ℝ, E)) (t : ℝ) :
    angFT (iteratedDeriv n f) t = (-(I*t))^n • angFT f t := by
  apply laplace_iteratedDeriv (f.smooth _)
  intro i _
  rw [← coe_iterDerivSchwartz]
  simp [SchwartzMap.integrable, -coe_iterDerivSchwartz]

lemma moment_angFT [CompleteSpace E] (n : ℕ) (f : 𝓢(ℝ, E)) :
    (∫ t : ℝ, (-(I*t))^n • angFT f t) = (2 * π) • iteratedDeriv n f 0 := by
  simp_rw [← angFT_iteratedDeriv_schwartz, ← coe_iterDerivSchwartz]
  let g := iterDerivSchwartz n f
  simpa only [neg_zero, angFT_zero] using angFT_inversion g.integrable
    (integrable_angFT_schwartz g) (g.continuous.continuousAt (x := 0))

open Polynomial

@[fun_prop] lemma temperate_eval_poly (p : Polynomial ℂ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ p.eval (x : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => simp only [eval_add]; exact ih.add jh
  | monomial n c => simp only [eval_monomial]; fun_prop

lemma integrable_multiplier {p : ℝ → ℂ} (hp : Function.HasTemperateGrowth p) (f : 𝓢(ℝ, E)) :
    Integrable (fun x ↦ p x • f x) := by
  have h := (SchwartzMap.smulLeftCLM E p f).integrable (μ := volume)
  rwa [SchwartzMap.smulLeftCLM_apply hp] at h

lemma deriv_angFT_schwartz (f : 𝓢(ℝ, E)) (t : ℝ) :
    deriv (angFT f) t = angFT (fun x ↦ (I*x) • f x) t :=
  (hasDerivAt_angFT f.integrable (integrable_multiplier (by fun_prop) f) t).deriv

lemma iteratedDeriv_angFT_schwartz (n : ℕ) (f : 𝓢(ℝ, E)) :
    iteratedDeriv n (angFT f) = angFT (fun x ↦ (I*x)^n • f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Function.HasTemperateGrowth (fun x : ℝ ↦ (I*x)^n) := by fun_prop
    rw [iteratedDeriv_succ, ih, ← SchwartzMap.smulLeftCLM_apply h]
    ext
    rw [deriv_angFT_schwartz, SchwartzMap.smulLeftCLM_apply h]
    simp only [← smul_assoc, smul_eq_mul, pow_succ']

open TopologicalSpace

theorem exists_poly_angFT (T : 𝓢(ℝ, ℂ) →L[ℂ] ℂ)
    (hT : ∀ f : 𝓓((⊤ : Opens ℝ), ℂ), 0 ∉ tsupport f → T f.toSchwartzMap = 0) :
    ∃ p : Polynomial ℂ, ∀ f, T f = ∫ x : ℝ, p.eval (x:ℂ) * angFT f x := by
  obtain ⟨N, c, hc⟩ := point_support_real T hT
  refine ⟨∑ i : Fin N, C (c i / ((2 * π : ℝ):ℂ)) * (-(C I * X))^i.val, fun f ↦ ?_⟩
  simp only [eval_finsetSum, Finset.sum_mul]
  rw [integral_finsetSum, hc]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [eval_mul, eval_C, eval_pow, eval_neg, eval_X, mul_assoc]
    rw [integral_const_mul]
    have hm := moment_angFT i.val f
    simp only [smul_eq_mul, real_smul] at hm
    rw [hm]
    have : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    field_simp
  · intro i _
    rw [← coe_angFTCLM]
    exact integrable_multiplier (temperate_eval_poly _) _

theorem integral_poly_angFT_eq_zero [CompleteSpace E] (p : Polynomial ℂ)
    (f : 𝓢(ℝ, E)) (hf : 0 ∉ tsupport f) :
    (∫ x : ℝ, p.eval (x:ℂ) • angFT f x) = 0 := by
  have hi q : Integrable (fun x : ℝ ↦ eval (x:ℂ) q • angFT f x) := by
    rw [← coe_angFTCLM]
    exact integrable_multiplier (temperate_eval_poly _) _
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    simp only [eval_add, add_smul]
    rw [integral_add (hi p) (hi q), ih, jh, add_zero]
  | monomial n c =>
    have he (x : ℂ) : eval x (monomial n c) = c * I^n * (-(I*x))^n := by
      rw [eval_monomial, mul_assoc, ← mul_pow, mul_neg, ← mul_assoc I I, I_mul_I]
      simp
    simp_rw [he, mul_smul (c * _)]
    rw [integral_smul, moment_angFT]
    rw [(notMem_tsupport_iff_eventuallyEq.mp hf).iteratedDeriv_eq]
    simp

end OAI.Analysis.Langlands
