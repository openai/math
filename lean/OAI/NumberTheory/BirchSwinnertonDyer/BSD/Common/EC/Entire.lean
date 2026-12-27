module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllMellin

/-!
# Entire continuation for elliptic curves over ℚ

See also `EllMellin.lean` for the completed function via modularity, and `Cap.lean`
for comparisons and deletion of Euler factors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Complex

variable (E : EC ℚ)

/-- Entire continuation of the elliptic L-function. -/
def entireL : ℂ → ℂ :=
  Classical.epsilon fun f => Differentiable ℂ f ∧ ∀ s : ℂ, 3/2 < s.re → f s = E.L s

/-- Completed elliptic L-function is entire with functional equation. -/
theorem completed_functional_equation (A : EC ℚ) :
    ∃ (N : ℕ) (ε : ℂ) (Λ : ℂ → ℂ),
    0 < N ∧ (ε = 1 ∨ ε = -1) ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 3/2 < s.re →
      Λ s = ((2 * Real.pi : ℂ) ^ s)⁻¹ * Gamma s * A.L s) ∧
    (∀ s : ℂ, Λ s = ε * (N : ℂ) ^ ((1 : ℂ) - s) * Λ (2 - s)) := by
  exact
       ⟨A.conductor,A.rootNumber,A.xi,A.conductor_pos,
        by exact_mod_cast A.rootNumber_eq, A.differentiable_xi,
        fun _ => A.xi_eq_L,A.xi_functional_equation⟩

open Filter

theorem entireL_eq_of {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (he : ∀ s : ℂ, 3/2 < s.re → f s = E.L s) :
    E.entireL = f := by
  let g := E.entireL
  obtain ⟨hg,hg'⟩ : Differentiable ℂ g ∧ ∀ s : ℂ, 3/2 < s.re → g s = E.L s :=
    Classical.epsilon_spec (show ∃ g, Differentiable ℂ g ∧ ∀ s : ℂ,
      3/2 < s.re → g s = E.L s from ⟨f,hf,he⟩)
  funext s
  have heq : g =ᶠ[nhds 2] f := by
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 3/2 < (2:ℂ).re))] with z hz
    rw [hg' z hz, he z hz]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => hg.analyticAt _) (fun _ _ => hf.analyticAt _)
    isPreconnected_univ (Set.mem_univ _) heq (Set.mem_univ s)

local notation "τ" => (2 * Real.pi : ℂ)
private theorem τ0 : τ ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem tau_diff : Differentiable ℂ (fun s : ℂ => τ ^ s) :=
  differentiable_id.const_cpow (Or.inl τ0)

/-- Functional equation data and recovery formula, including at the negative integers. -/
theorem entireL_completed :
    Differentiable ℂ E.entireL ∧
    (∀ s : ℂ, 3/2 < s.re → E.entireL s = E.L s) ∧
    ∃ (N : ℕ) (ε : ℂ) (Λ : ℂ → ℂ),
    0 < N ∧ (ε = 1 ∨ ε = -1) ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 3/2 < s.re →
      Λ s = (τ ^ s)⁻¹ * Gamma s * E.L s) ∧
    (∀ s : ℂ, Λ s = ε * (N : ℂ) ^ ((1 : ℂ) - s) * Λ (2 - s)) ∧
    E.entireL = fun s => τ ^ s * Λ s * (Gamma s)⁻¹ := by
  obtain ⟨N,ε,Λ,hN,hε,hΛ,h,he⟩ := completed_functional_equation E
  let f (s : ℂ) := τ ^ s * Λ s * (Gamma s)⁻¹
  have hf : Differentiable ℂ f :=
    (tau_diff.mul hΛ).mul differentiable_one_div_Gamma
  have hfe (s : ℂ) (hs : 3/2 < s.re) : f s = E.L s := by
    unfold f
    rw [h s hs]
    have hg := Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
    have ht : τ ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl τ0)
    field_simp
  rw [E.entireL_eq_of hf hfe]
  exact ⟨hf,hfe,N,ε,Λ,hN,hε,hΛ,h,he,rfl⟩

theorem entireL_differentiable : Differentiable ℂ E.entireL :=
  E.entireL_completed.1

theorem entireL_eq_L {s : ℂ} (hs : 3/2 < s.re) : E.entireL s = E.L s :=
  E.entireL_completed.2.1 s hs

theorem entireL_neg_nat (n : ℕ) : E.entireL (-n) = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := E.entireL_completed.2.2
  rw [h]
  simp [Gamma_neg_nat_eq_zero]

private theorem invGamma_rec :
    (fun s : ℂ => (Gamma s)⁻¹) = fun s : ℂ => s * (Gamma (s+1))⁻¹ := by
  funext s
  by_cases hs : s = 0
  · simp [hs]
  rw [Gamma_add_one _ hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

theorem hasDerivAt_invGamma_neg_nat (n : ℕ) :
    HasDerivAt (fun s => (Gamma s)⁻¹) ((-1)^n * n.factorial) (-n) := by
  let f (s : ℂ) := (Gamma s)⁻¹
  have step {z d : ℂ} (h : HasDerivAt f d (z+1)) :
      HasDerivAt f (f (z+1) + z*d) z := by
    have h' : HasDerivAt (fun s => f (s+1)) d z := by
      simpa only [Function.comp_def, mul_one] using h.comp z ((hasDerivAt_id' z).add_const 1)
    nth_rw 1 [show f = (fun s => s * f (s+1)) from invGamma_rec]
    simpa only [one_mul] using (hasDerivAt_id' z).fun_mul h'
  induction n with
  | zero =>
    simpa [f] using step (z := 0) (differentiable_one_div_Gamma _).hasDerivAt
  | succ n ih =>
    have e : -(n.succ:ℂ) + 1 = -n := by push_cast; ring
    have h := step (z := -(n.succ:ℂ)) (d := (-1)^n * n.factorial) (by rw [e]; exact ih)
    rw [e] at h
    rw [show f (-n) = 0 by simp [f, Gamma_neg_nat_eq_zero], zero_add] at h
    convert h using 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- Differentiated functional equation at the trivial zeros, with constants. -/
theorem deriv_entireL_neg_nat :
    ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ (ε = 1 ∨ ε = -1) ∧ ∀ n : ℕ,
      deriv E.entireL (-n) =
        (ε * (-1)^n * (n.factorial : ℂ) * ((n+1).factorial : ℂ) *
          (N : ℂ)^(n+1) / τ^(n+(n+2))) * E.L ((n+2:ℕ) : ℂ) := by
  obtain ⟨N,ε,Λ,hN,hε,hΛ,h,he,hef⟩ := E.entireL_completed.2.2
  refine ⟨N,ε,hN,hε,fun n => ?_⟩
  have hg : Gamma ((n+2:ℕ) : ℂ) = (n+1).factorial :=
    (Nat.cast_succ (n+1) (R := ℂ)) ▸ Gamma_nat_eq_factorial _
  have hr : 3/2 < ((n+2:ℕ) : ℂ).re := by simp; linarith [(n.cast_nonneg (α := ℝ))]
  have hd := (((tau_diff _).hasDerivAt.fun_mul (hΛ _).hasDerivAt).fun_mul
    (hasDerivAt_invGamma_neg_nat n)).deriv
  rw [hef, hd, Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_add, he,
    show (2:ℂ) - -n = ((n+2:ℕ) : ℂ) by push_cast; ring, h _ hr,
    show (1:ℂ) - -n = ((n+1:ℕ) : ℂ) by push_cast; ring, hg,
    cpow_neg, cpow_natCast, cpow_natCast, cpow_natCast, div_eq_mul_inv, pow_add τ n (n+2), mul_inv]
  ring

theorem deriv_entireL_two_sub {m : ℕ} (hm : 2 ≤ m)
    (P : IntermediateField ℚ ℂ) (hπ : (Real.pi : ℂ) ∈ P) :
    ∃ c ∈ P, c ≠ 0 ∧ deriv E.entireL (2-m) = c * E.L m := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
  obtain ⟨N,ε,hN,hε,h⟩ := E.deriv_entireL_neg_nat
  rw [show (2:ℂ) - ((n+2:ℕ):ℂ) = -n by push_cast; ring, h]
  refine ⟨_, ?_, ?_, rfl⟩
  · have hεP : ε ∈ P := by rcases hε with rfl|rfl <;> simp
    have hm1 := neg_mem (one_mem P)
    exact div_mem (mul_mem (mul_mem (mul_mem (mul_mem hεP (pow_mem hm1 _))
      (natCast_mem _ _)) (natCast_mem _ _)) (pow_mem (natCast_mem _ _) _))
      (pow_mem (mul_mem (ofNat_mem _ _) hπ) _)
  · have hε0 : ε ≠ 0 := by rcases hε with rfl|rfl <;> norm_num
    have hf (i : ℕ) : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have ht := τ0
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hε0 (by simp)) (hf _))
        (hf _)) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne'))) (pow_ne_zero _ ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
