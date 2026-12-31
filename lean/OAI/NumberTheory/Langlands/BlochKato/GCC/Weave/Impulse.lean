module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Operator exponentials on vectors
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open NormedSpace

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

private theorem exp_sum {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] (x : E) :
    HasSum (fun n => (n.factorial : ℂ)⁻¹ • x ^ n) (exp x) := by
  have h := expSeries_hasSum_exp (𝕂 := ℂ) x
  rwa [expSeries_apply_eq'] at h

theorem exp_vec (A : V →L[ℂ] V) (v : V) :
    HasSum (fun n => (n.factorial : ℂ)⁻¹ • (A ^ n) v) (exp A v) := by
  let := FiniteDimensional.complete ℂ V
  have h := (ContinuousLinearMap.apply ℂ V v).hasSum (exp_sum A)
  simp only [map_smul] at h
  exact h

theorem exp_stable {A : V →L[ℂ] V} {S : Submodule ℂ V}
    (h : ∀ v ∈ S, A v ∈ S) (v) (hv : v ∈ S) : exp A v ∈ S := by
  have m (n : ℕ) : (A ^ n) v ∈ S := by
    induction n with
    | zero => rw [pow_zero]; exact hv
    | succ n ih => rw [pow_succ']; exact h _ ih
  apply S.closed_of_finiteDimensional.mem_of_tendsto (exp_vec A v)
  exact Filter.Eventually.of_forall fun s => S.sum_mem fun n _ => S.smul_mem _ (m n)

theorem exp_intertwine (F : V →ₗ[ℂ] W) (A : V →L[ℂ] V) (B : W →L[ℂ] W)
    (h : ∀ v, F (A v) = B (F v)) (v) : F (exp A v) = exp B (F v) := by
  have m (n : ℕ) : F ((A ^ n) v) = (B ^ n) (F v) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,h,ih]
      rfl
  have k := F.toContinuousLinearMap.hasSum (exp_vec A v)
  simp only [LinearMap.coe_toContinuousLinearMap',map_smul,m] at k
  exact k.unique (exp_vec B (F v))

theorem exp_eigen (A : V →L[ℂ] V) {v} (c : ℂ) (h : A v = c • v) :
    exp A v = Complex.exp c • v := by
  have m (n : ℕ) : (A ^ n) v = c ^ n • v := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ]
  rw [Complex.exp_eq_exp_ℂ]
  apply (exp_vec A v).unique
  simpa [m,smul_smul] using (exp_sum c).smul_const v

theorem deriv_exp_vec (A : V →L[ℂ] V) (v : V) :
    HasDerivAt (fun t : ℝ => exp (t • A) v) (A v) 0 := by
  let := FiniteDimensional.complete ℂ V
  have h := hasDerivAt_exp_smul_const A (0:ℝ)
  rw [zero_smul,exp_zero,one_mul] at h
  exact ((ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h

theorem eigen_of_exp (A : V →L[ℂ] V) (v : V) (c : ℂ)
    (h : ∀ t : ℝ, exp (t • A) v = Complex.exp (t • c) • v) : A v = c • v := by
  have d := deriv_exp_vec A v
  rw [funext h,Complex.exp_eq_exp_ℂ] at d
  have k := hasDerivAt_exp_smul_const c (0:ℝ)
  rw [zero_smul,exp_zero,one_mul] at k
  let F := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  exact d.unique (F.hasFDerivAt.comp_hasDerivAt 0 k)

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
