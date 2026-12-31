module

public import OAI.Analysis.Langlands.QuadraticGaussians
public import OAI.Analysis.Langlands.SchwartzSlice
public import OAI.Analysis.Langlands.SchwartzCurve
public import OAI.Analysis.Langlands.SchwartzModulation
public import OAI.Analysis.Langlands.SchwartzDensity
import Mathlib.Analysis.LocallyConvex.Separation
import OAI.Analysis.Langlands.BasisDerivative
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Density of polynomial-Gaussians via entire generating functions
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

open Topology Filter
open scoped SchwartzMap ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]


lemma hasDerivAt_complex_schwartz_clm {f g : ℂ → 𝓢(E, F)}
    (hd : ∀ x z, HasDerivAt (fun w ↦ f w x) (g z x) z)
    (hg : Continuous g) (T : 𝓢(E, F) →L[ℂ] G) (z : ℂ) :
    HasDerivAt (fun w ↦ T (f w)) (T (g z)) z := by
  have h (v w : ℂ) : HasLineDerivAt ℝ (fun x ↦ T (f x)) (v • T (g w)) w v := by
    have hl (t : ℝ) : HasDerivAt (fun s : ℝ ↦ w + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add w
    have H := hasDerivAt_schwartz_clm (f := fun t ↦ f (w + t • v))
      (g := fun t ↦ v • g (w + t • v)) (fun x t ↦ (hd x _).scomp t (hl t))
      (by fun_prop) (T.restrictScalars ℝ) 0
    simpa [HasLineDerivAt] using H
  obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] G, HasFDerivAt (fun w ↦ T (f w)) D z :=
    ⟨_, hasFDerivAt_of_basis basisOneI (fun i ↦ Eventually.of_forall (h _))
      fun _ ↦ by fun_prop⟩
  have he v : D v = v • T (g z) := (hD.hasLineDerivAt v).unique (h v z)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa only [he] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hD

variable [FiniteDimensional ℝ E] {q : E → ℝ}

private lemma gauss_joint (hq : IsPosQuad q) (L : E →L[ℝ] ℂ) :
    ∃ a : ℝ, ∃ f : 𝓢(ℂ × E, ℂ), ∀ z x,
      f (z,x) = exp (z*L x + ((-π*q x - a*‖z‖^2 : ℝ) : ℂ)) := by
  obtain ⟨e, he⟩ := hq.exists_equivL
  let C := ‖L.comp e.symm.toContinuousLinearMap‖
  have hC x : ‖L x‖ ≤ C * ‖e x‖ := by
    simpa [C] using (L.comp e.symm.toContinuousLinearMap).le_opNorm (e x)
  obtain ⟨b, hb⟩ := hq.linear_bound 1
  let g (y : ℂ × E) := y.1*L y.2 + ((-π*q y.2 - (1+C^2)*‖y.1‖^2 : ℝ) : ℂ)
  refine ⟨_, expSchwartz (f := g) ?_ ?_, fun _ _ ↦ rfl⟩
  · have := hq.hasTemperateGrowth
    have h1 : Function.HasTemperateGrowth (Prod.fst : ℂ × E → _) :=
      (ContinuousLinearMap.fst ℝ ℂ E).hasTemperateGrowth
    have h2 : Function.HasTemperateGrowth (Prod.snd : ℂ × E → _) :=
      (ContinuousLinearMap.snd ℝ ℂ E).hasTemperateGrowth
    have h3 : Function.HasTemperateGrowth (fun x : ℂ × E ↦ ‖x.1‖^2) :=
      (Function.hasTemperateGrowth_norm_sq _).comp h1
    unfold g
    fun_prop
  · refine ⟨1, zero_lt_one, b+1, ?_⟩
    rintro ⟨z, x⟩
    simp only [g, add_re, ofReal_re, one_mul, Prod.norm_mk]
    have h : (z*L x).re ≤ ‖z‖ * (C * ‖e x‖) :=
      (re_le_norm _).trans (by rw [norm_mul]; gcongr; exact hC x)
    have hx := hb x
    rw [he] at hx ⊢
    linarith [sq_nonneg (‖z‖-1/2), sq_nonneg (‖e x‖-C*‖z‖),
      sq_nonneg (C*‖z‖), mul_nonneg (by linarith [Real.two_le_pi] : 0 ≤ π - 3/2)
        (sq_nonneg ‖e x‖),
      show max ‖z‖ ‖x‖ ≤ ‖z‖+‖x‖ by simp]

lemma exists_gauss_generating (hq : IsPosQuad q) (L : E →L[ℝ] ℂ) :
    ∃ f : ℂ → 𝓢(E, ℂ), Continuous f ∧ ∀ z x, f z x = exp (z*L x) * hq.gauss x := by
  obtain ⟨a, g, hg⟩ := gauss_joint hq L
  refine ⟨fun z ↦ exp ((a*‖z‖^2 : ℝ) : ℂ) • slice g z,
    (show Continuous (fun z : ℂ ↦ exp ((a*‖z‖^2 : ℝ) : ℂ)) by fun_prop).smul (continuous_slice continuous_const continuous_id), ?_⟩
  intro z x
  change exp _ * g (z,x) = _
  rw [hg, IsPosQuad.gauss_apply, ofReal_exp, ← exp_add, ← exp_add]
  congr 1; push_cast; ring

lemma gauss_moment_zero (hq : IsPosQuad q) (T : 𝓢(E, ℂ) →L[ℂ] ℂ)
    (hT : ∀ f ∈ gaussSubmodule q, T f = 0)
    (L : E →L[ℝ] ℂ) (g : 𝓢(E, ℂ)) (hg : ∀ x, g x = exp (L x) * hq.gauss x) :
    T g = 0 := by
  obtain ⟨f, hf, he⟩ := exists_gauss_generating hq L
  let d (n : ℕ) (z : ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x ↦ L x ^ n) (f z)
  have hd n z x : d n z x = L x ^ n * (exp (z*L x) * hq.gauss x) := by
    rw [← he]
    exact SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) _ _
  let h n z := T (d n z)
  have hh n z : HasDerivAt (h n) (h (n+1) z) z := by
    refine hasDerivAt_complex_schwartz_clm (g := d (n+1)) ?_
      (ContinuousLinearMap.continuous _ |>.comp hf) T z
    intro x w
    simp only [hd, pow_succ]
    convert! ((((hasDerivAt_id' w).mul_const (L x)).cexp.mul_const (hq.gauss x)).const_mul
      (L x ^ n)) using 1
    ring
  have hi n : iteratedDeriv n (h 0) = h n := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ, ih]; exact funext fun z ↦ (hh n z).deriv
  have hz n : h n 0 = 0 := by
    apply hT
    refine ⟨fun x ↦ L x ^ n, ?_, fun x ↦ by simp [hd]⟩
    induction n with
    | zero => simpa using (IsRealPoly.const (E := E) 1)
    | succ n ih => simp only [pow_succ]; exact ih.mul (.linear L.toLinearMap)
  have : g = d 0 1 := SchwartzMap.ext fun x ↦ by simp [hd, hg]
  rw [this]
  change h 0 1 = 0
  rw [← taylorSeries_eq_of_entire (fun z ↦ (hh 0 z).differentiableAt) 0 1]
  simp [hi, hz]

lemma zero_of_modulate (T : 𝓢(E, ℂ) →L[ℂ] ℂ) (f : 𝓢(E, ℂ)) (hf : ∀ x, f x ≠ 0)
    (hT : ∀ L, T (modulate L f) = 0) : ∀ g, T g = 0 := by
  refine congrFun (TestFunction.denseRange_toSchwartzMap.equalizer T.continuous
    continuous_const (funext fun g ↦ ?_))
  let q : 𝓢(E, ℂ) := g.hasCompactSupport.mul_right.toSchwartzMap
    (g.contDiff.mul ((f.smooth ⊤).inv hf))
  refine vanishes_mul_of_modulate T f hT q _ (fun x ↦ ?_)
  change g x = g x * (f x)⁻¹ * f x
  rw [inv_mul_cancel_right₀ (hf x)]

lemma dense_submodule_of_dual {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℂ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    (S : Submodule ℂ X)
    (h : ∀ T : X →L[ℂ] ℂ, (∀ x ∈ S, T x = 0) → ∀ x, T x = 0) : Dense (S : Set X) := by
  intro x
  by_contra hx
  obtain ⟨T, u, hu, hx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (S.restrictScalars ℝ).convex.closure isClosed_closure hx
  have hT y (hy : y ∈ S) : T y = 0 := by
    by_contra hy'
    have ht := hu _ (subset_closure (S.smul_mem ((u : ℂ) / T y) hy))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy'] at ht
    exact lt_irrefl u ht
  have ht := hu _ (subset_closure S.zero_mem)
  rw [map_zero] at ht
  rw [h T hT] at hx
  exact lt_asymm ht hx

theorem dense_gaussSubmodule (hq : IsPosQuad q) :
    Dense (gaussSubmodule q : Set 𝓢(E, ℂ)) := by
  refine dense_submodule_of_dual _ fun T hT ↦ zero_of_modulate T hq.gauss ?_ ?_
  · intro x; rw [IsPosQuad.gauss_apply, ofReal_exp]; exact exp_ne_zero _
  · intro L
    exact gauss_moment_zero hq T hT (charExponent L) _ fun x ↦ modulate_apply_exp L _ x

end OAI.Analysis.Langlands
