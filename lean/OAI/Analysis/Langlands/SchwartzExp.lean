module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Schwartz estimates for exponentials
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex
open scoped Real

namespace OAI.Analysis.Langlands

open scoped ContDiff SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


lemma norm_iteratedFDeriv_cexp_linear_le (L : E →L[ℝ] ℂ) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ exp (L y)) x‖ ≤ Real.exp (L x).re * ‖L‖ ^ n := by
  induction n with
  | zero => simp [norm_exp]
  | succ n ih =>
    let f := fun y ↦ exp (L y)
    let A : ℂ →L[ℝ] E →L[ℝ] ℂ :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight L).restrictScalars ℝ
    have hA : ‖A‖ ≤ ‖L‖ :=
      A.opNorm_le_bound (norm_nonneg _) fun z ↦ by
        change ‖z • L‖ ≤ _
        rw [norm_smul, mul_comm]
    have hf : ContDiff ℝ (n : ℕ∞ω) f := L.contDiff.cexp
    have h : (fun y ↦ fderiv ℝ f y) = A ∘ f :=
      funext fun _ ↦ L.hasFDerivAt.cexp.fderiv
    rw [iteratedFDeriv_succ_eq_comp_right, h, Function.comp_apply,
      LinearIsometryEquiv.norm_map, pow_succ, ← mul_assoc, mul_comm _ ‖L‖]
    exact (A.norm_iteratedFDeriv_comp_left hf.contDiffAt le_rfl).trans
      (mul_le_mul hA ih (norm_nonneg _) (norm_nonneg _))

lemma norm_iteratedFDeriv_cexp_le (n : ℕ) (x : ℂ) :
    ‖iteratedFDeriv ℝ n exp x‖ ≤ Real.exp x.re := by
  simpa using norm_iteratedFDeriv_cexp_linear_le (ContinuousLinearMap.id ℝ ℂ) n x

lemma norm_iteratedFDeriv_cexp_of_hasTemperateGrowth {f : E → ℂ}
    (hf : Function.HasTemperateGrowth f) (n : ℕ) :
    ∃ d C, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n (exp ∘ f) x‖ ≤
      C * (1 + ‖x‖) ^ (d : ℕ) * Real.exp (f x).re := by
  obtain ⟨d, C, hC, hc⟩ := hf.norm_iteratedFDeriv_le_uniform n
  refine ⟨d*n, n.factorial * (1+C)^n, by positivity, fun x ↦ ?_⟩
  have hD : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i f x‖ ≤ ((1+C)*(1 + ‖x‖)^d)^i := by
    intro i hi hi'
    refine (hc i hi' x).trans (le_trans ?_ (le_self_pow₀ ?_ (by omega)))
    · gcongr; linarith
    · exact one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by simp))
  refine (norm_iteratedFDeriv_comp_le contDiff_exp hf.1 (WithTop.coe_le_coe.mpr le_top)
    x (fun i _ ↦ norm_iteratedFDeriv_cexp_le i _) hD).trans ?_
  rw [pow_mul, mul_pow]
  exact le_of_eq (by ring)

/-- Exponential times polynomial bound. -/
lemma poly_exp_bound {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) :
    ∃ C, ∀ x : ℝ, 0 ≤ x → (1 + x)^n * Real.exp (b - a*x) ≤ C := by
  refine ⟨Real.exp (b+a) * n.factorial / a^n, fun x hx ↦ ?_⟩
  have hp := (div_le_iff₀ (by exact_mod_cast n.factorial_pos : 0 < (n.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp ((1+x)*a) (by positivity) n)
  rw [le_div_iff₀ (by positivity), mul_right_comm, ← mul_pow]
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm, ← Real.exp_add]
  exact le_of_eq (by ring_nf)

/-- Exponential of a temperate growth function with real part
bounded by `O(1) - a ‖x‖`, bundled as a Schwartz function. -/
def expSchwartz {f : E → ℂ} (hf : Function.HasTemperateGrowth f)
    (hd : ∃ a > 0, ∃ b, ∀ x, (f x).re ≤ b - a * ‖x‖) :
    𝓢(E, ℂ) where
  toFun := exp ∘ f
  smooth' := by exact contDiff_exp.comp hf.1
  decay' k n := by
    obtain ⟨a, ha, b, hb⟩ := hd
    obtain ⟨d, C, hC, hc⟩ := norm_iteratedFDeriv_cexp_of_hasTemperateGrowth hf n
    obtain ⟨D, hD⟩ := poly_exp_bound ha b (k+d)
    refine ⟨C*D, fun x ↦ ?_⟩
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x)
      (le_add_of_nonneg_left zero_le_one) k) (hc x) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc C, mul_left_comm, ← mul_assoc ((1+‖x‖)^k), ← pow_add]
    apply mul_le_mul_of_nonneg_left _ hC
    exact le_trans (by gcongr; exact hb x) (hD _ (norm_nonneg x))

@[simp] lemma expSchwartz_apply {f : E → ℂ} (hf : Function.HasTemperateGrowth f)
    (hd : ∃ a > 0, ∃ b, ∀ x, (f x).re ≤ b - a * ‖x‖) (x : E) :
    expSchwartz hf hd x = exp (f x) := rfl

lemma hasTemperateGrowth_cexp {f : E → ℂ} (hf : Function.HasTemperateGrowth f)
    {C : ℝ} (hc : ∀ x, (f x).re ≤ C) : Function.HasTemperateGrowth (exp ∘ f) := by
  refine ⟨contDiff_exp.comp hf.1, fun n ↦ ?_⟩
  obtain ⟨d, K, hK, hk⟩ := norm_iteratedFDeriv_cexp_of_hasTemperateGrowth hf n
  refine ⟨d, K * Real.exp C, ?_⟩
  intro x
  rw [mul_right_comm]
  exact (hk x).trans (by gcongr; exact hc x)

end OAI.Analysis.Langlands
