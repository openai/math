module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Topology.Algebra.Module.Basic
import OAI.NumberTheory.Transcendence.Shared.DenseNF
import OAI.NumberTheory.Transcendence.Geo.An.IFT
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SimultaneousDescent

/-!
# Perturbing for quadratic tests
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Set Filter Topology

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [Module.Finite ℂ E]
  {J : Type}

open Analytic

lemma tune (p : J → E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (x : E)
    (h : ∀ t, (∀ j, p j x t + p j t x = 0) → t = 0) :
    ∃ᶠ y in 𝓝 x, ∀ t,
      (∀ j, p j y y ∈ qbar → p j y t + p j t y = 0) → t = 0 := by
  obtain ⟨ι,_,j,e,key⟩ := extract_dual (fun i => p i x + (p i).flip x) h
  let := Fintype.ofFinite ι
  let a := e.symm
  let B (i : ι) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((p (j i)).compl₁₂ a.toLinearMap a.toLinearMap)).toContinuousLinearMap
  let f z i := B i z z
  have hd z := hasStrictFDerivAt_pi.mpr (fun i =>
    (B i).hasStrictFDerivAt.clm_apply (hasStrictFDerivAt_id z))
  have dz z w i :
      fderiv ℂ f z w i = p (j i) (a z) (a w) + p (j i) (a w) (a z) := by
    exact congrFun (DFunLike.congr_fun (hd z).hasFDerivAt.fderiv w) i
  have an : ContDiff ℂ ⊤ f := by unfold f; fun_prop
  have iso : HolIsoAt f (e x) := by
    apply HolIsoAt.of_fderiv_bijective (holAt_iff.mpr an.contDiffAt.analyticAt)
    have eq : ⇑(fderiv ℂ f (e x)) = id := by
      funext v i
      rw [dz,show a (e x) = x from e.symm_apply_apply x]
      exact (key (a v) i).symm.trans (congrFun (e.apply_symm_apply v) i)
    rw [eq]
    exact Function.bijective_id
  have d : Dense (qbar : Set ℂ) := dense_of_I_mem (Complex.isIntegral_I ℚ)
  have t := mem_closure_iff_frequently.mp
    (dense_pi (s := fun _ : ι => (qbar : Set ℂ)) univ (fun _ _ => d) (f (e x)))
  rw [← iso.map_nhds_eq,frequently_map] at t
  intro neg
  have m : Tendsto a (𝓝 (e x)) (𝓝 x) := by
    nth_rw 2 [← e.symm_apply_apply x]
    exact a.toLinearMap.continuous_of_finiteDimensional.tendsto (e x)
  obtain ⟨z,hz,k,g⟩ := (t.and_eventually (iso.eventually.and (m.eventually neg))).exists
  refine g (fun v hv => e.injective (k.fderiv_bijective.1 ?_))
  funext i
  rw [dz,show a (e v) = v from e.symm_apply_apply v,map_zero,map_zero]
  exact hv _ (hz i trivial)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
