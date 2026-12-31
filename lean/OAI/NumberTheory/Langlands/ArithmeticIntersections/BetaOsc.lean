module

public import OAI.NumberTheory.Langlands.BetaDefs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.Oscillation

/-!
# Logarithmic variation laws

Smoothness and bounds arising from P1 modes:variation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Complex MeasureTheory
open Filter
open scoped ContDiff

/-- Oscillatory integral used in the variation law. -/
def betaOsc (S : Set Nat.Primes) (b : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x, (exp (-I * t * x) - 1) * b x ∂betaMeasure S

/-- Frequency variation formula (η has density `-b` against β). -/
structure HasBetaVariation (S : Set Nat.Primes) (b : ℝ → ℂ) (r : ℝ → ℝ) : Prop where
  sparse : IsSparse S
  measurable : Measurable b
  bound (x) : ‖b x‖ ≤ 1
  eq (t) : r t = r 0 - 2 * (betaOsc S b t).re

variable {S : Set Nat.Primes} {b : ℝ → ℂ} {r : ℝ → ℝ}

@[simp] lemma betaOsc_zero (S : Set Nat.Primes) (b : ℝ → ℂ) : betaOsc S b 0 = 0 := by
  simp [betaOsc]

lemma integrable_betaOsc (hS : IsSparse S) (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1)
    (t : ℝ) :
    Integrable (fun x : ℝ => (exp (-I * t * x) - 1) * b x) (betaMeasure S) := by
  refine (hS.integrable_beta_min (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 2)).mono'
    (by fun_prop) ?_
  filter_upwards [betaMeasure_ae_pos S] with x hx
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hb x)).trans ?_
  simpa [abs_of_pos hx] using norm_exp_neg_I_sub_one t x

lemma betaOsc_sub_le (hS : IsSparse S) (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1)
    (t u : ℝ) :
    ‖betaOsc S b t - betaOsc S b u‖ ≤
      ∫ x, min (|t-u| * x) 2 ∂betaMeasure S := by
  unfold betaOsc
  rw [← integral_sub (integrable_betaOsc hS hm hb _) (integrable_betaOsc hS hm hb _)]
  refine norm_integral_le_of_norm_le (hS.integrable_beta_min (abs_nonneg _) (by norm_num)) ?_
  filter_upwards [betaMeasure_ae_pos S] with x hx
  rw [← sub_mul, sub_sub_sub_cancel_right, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hb x)).trans ?_
  have e : -I * t * x = -I * (t-u : ℝ) * x + -I * u * x := by push_cast; ring
  rw [e, exp_add, ← sub_one_mul, norm_mul, norm_exp (-I * u * x)]
  simpa [abs_of_pos hx] using norm_exp_neg_I_sub_one (t-u) x

lemma HasBetaVariation.sub_le (h : HasBetaVariation S b r) (t u : ℝ) :
    |r t - r u| ≤ 2 * ∫ x, min (|t-u| * x) 2 ∂betaMeasure S := by
  rw [abs_sub_comm, h.eq u, h.eq t, sub_sub_sub_cancel_left, ← mul_sub, ← sub_re, abs_mul,
    abs_two]
  gcongr
  exact (abs_re_le_norm _).trans (betaOsc_sub_le h.sparse h.measurable h.bound t u)

/-- Absolute implied constant (P1 modes:increment). -/
lemma betaVariation_sub_le_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set Nat.Primes} {b : ℝ → ℂ} {r : ℝ → ℝ},
      HasBetaVariation S b r → ∀ t u, |r t - r u| ≤
        C * (Real.log (2 + |t-u|) + ∑' p : S, primeWeight (p,1)) := by
  obtain ⟨C, hC, hi⟩ := integral_beta_min_uniform
  refine ⟨2 * C, by positivity, fun h t u => (h.sub_le t u).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi _ h.sparse _ (abs_nonneg _)) (by norm_num)

lemma betaVariation_sub_le_log (hS : IsSparse S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℝ → ℂ} {r : ℝ → ℝ},
      HasBetaVariation S b r → ∀ t u, |r t - r u| ≤ C * Real.log (2 + |t-u|) := by
  obtain ⟨C, hC, hi⟩ := hS.integral_beta_min_bound
  refine ⟨2 * C, by positivity, fun h t u => (h.sub_le t u).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi _ (abs_nonneg _)) (by norm_num)

lemma HasBetaVariation.log_bound (h : HasBetaVariation S b r) :
    ∃ C : ℝ, ∀ t, |r t| ≤ C * Real.log (2 + |t|) := by
  obtain ⟨C, _, hi⟩ := betaVariation_sub_le_log h.sparse
  refine ⟨C + |r 0| / Real.log 2, fun t => ?_⟩
  rw [add_mul]
  have e := hi h t 0
  rw [sub_zero] at e
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans e)).trans ?_
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
  gcongr
  exact le_add_of_nonneg_right (abs_nonneg _)

/-- Smoothness criterion via an ordinary-derivative tower. -/
lemma contDiff_of_tower {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℕ → ℝ → F) (hf : ∀ n x, HasDerivAt (f n) (f (n+1) x) x) (n : ℕ) :
    ContDiff ℝ ∞ (f n) := by
  have d i : Differentiable ℝ (f i) := fun x => (hf _ _).differentiableAt
  have e i : deriv (f i) = f (i+1) := funext fun x => (hf _ _).deriv
  apply contDiff_infty.mpr
  intro k
  induction k generalizing n with
  | zero => simpa using (d n).continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, e]
    exact ⟨d n, by simp, ih _⟩

lemma contDiff_betaOsc (hS : IsSparse S) (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ContDiff ℝ ∞ (betaOsc S b) := by
  let f (n : ℕ) (t x : ℝ) :=
    ((-I * x)^n * exp (-I * t * x) - if n = 0 then 1 else 0) * b x
  have f0 t : f 0 t = fun x : ℝ => (exp (-I * t * x) - 1) * b x := by simp [f]
  have fm n t : Measurable (f n t) := by dsimp [f]; fun_prop
  have bd n (x : ℝ) (hx : 0 < x) t : ‖f (n+1) t x‖ ≤ x^(n+1) := by
    simpa [f, norm_exp, abs_of_pos hx] using
      mul_le_of_le_one_right (pow_nonneg hx.le (n+1)) (hb x)
  have fi n t : Integrable (f n t) (betaMeasure S) := by
    cases n with
    | zero => rw [f0]; exact integrable_betaOsc hS hm hb t
    | succ n =>
      exact (hS.integrable_beta_pow n).mono' (fm _ _).aestronglyMeasurable
        ((betaMeasure_ae_pos S).mono fun x hx => bd n x hx t)
  have fd n x t : HasDerivAt (fun u => f n u x) (f (n+1) t x) t := by
    have dh : HasDerivAt (fun u : ℝ => exp (-I * u * x))
        (exp (-I * t * x) * (-I * x)) t := by
      simpa using ((((ofRealCLM.hasDerivAt).const_mul (-I)).mul_const (x : ℂ)).cexp (x := t))
    have eq : f (n+1) t x =
        ((-I * x)^n * (exp (-I * t * x) * (-I * x))) * b x := by
      unfold f
      rw [ite_eq_right (Nat.succ_ne_zero _), pow_succ, sub_zero]
      ac_rfl
    rw [eq]
    exact ((dh.const_mul _).sub_const _).mul_const _
  rw [show betaOsc S b = (fun t => ∫ x, f 0 t x ∂betaMeasure S) by ext t : 1; simp [f0, betaOsc]]
  refine contDiff_of_tower (fun n t => ∫ x, f n t x ∂betaMeasure S) (fun n t => ?_) 0
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f n) (F' := f (n+1)) univ_mem
    (Eventually.of_forall fun _ => (fm _ _).aestronglyMeasurable) (fi n t)
    (fm _ _).aestronglyMeasurable
    ((betaMeasure_ae_pos S).mono fun x hx u _ => bd n x hx u)
    (hS.integrable_beta_pow n)
    (Eventually.of_forall fun x u _ => fd n x u)).2

lemma HasBetaVariation.smooth (h : HasBetaVariation S b r) : ContDiff ℝ ∞ r := by
  rw [funext h.eq]
  exact contDiff_const.sub (contDiff_const.mul (reCLM.contDiff.comp
    (contDiff_betaOsc h.sparse h.measurable h.bound)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections
