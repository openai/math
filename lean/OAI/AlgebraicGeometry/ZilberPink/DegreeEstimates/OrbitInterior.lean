module

public import OAI.AlgebraicGeometry.ZilberPink.Period.FilteredRank
public import OAI.AlgebraicGeometry.ZilberPink.Jet.OpenOrbit
import OAI.NumberTheory.Transcendence.Shared.Matrix.Exp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Orbit projection has interior

Provides the analytic input on polynomial spans for the jet argument.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups Matrix

open Function Module Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge NormedSpace
open scoped Matrix.Norms.Elementwise

lemma interior_proj_near {i E : Type} [Fintype i]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → i → ℂ} {x : E} {f' : E →L[ℂ] (i → ℂ)} (hf : HasStrictFDerivAt f f' x)
    {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ p : Fin (finrank ℂ f'.range) ↪ i,
      (interior ((fun y => f y ∘ p) '' U)).Nonempty := by
  obtain ⟨A,p,-,hr,e⟩ := exists_mat_pivot f'.range (Fintype.card_fin _).symm
  refine ⟨p,f x ∘ p,?_⟩
  let q := (LinearMap.funLeft ℂ ℂ p).toContinuousLinearMap
  have s : Surjective (q.comp f') := by
    intro v
    obtain ⟨y,hy⟩ : A *ᵥ v ∈ f'.range := hr.le ⟨v,rfl⟩
    exact ⟨y, by
      change f' y = _ at hy
      rw [ContinuousLinearMap.comp_apply, hy]
      change (A.submatrix p id) *ᵥ v = v
      rw [e, one_mulVec]⟩
  have eq := (q.hasStrictFDerivAt.comp x hf).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr s)
  exact mem_interior_iff_mem_nhds.mpr (eq ▸ image_mem_map hU)

lemma interior_proj {i E : Type} [Fintype i]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → i → ℂ} {x : E} {f' : E →L[ℂ] (i → ℂ)} (hf : HasStrictFDerivAt f f' x) :
    ∃ p : Fin (finrank ℂ f'.range) ↪ i,
      (interior (Set.range fun y => f y ∘ p)).Nonempty := by
  simpa using interior_proj_near hf (U := Set.univ) Filter.univ_mem

theorem openOrbit {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (GL n ℂ)} (h : ZClosed (SetLike.coe G))
    (e : TensorExpr) (v : e.idx n → ℂ) :
    Jet.OpenOrbit G e v (finrank ℂ ((tangent G).map (launch e v))) := by
  let p := ((tensorLieAction e ℂ).comp (tangent G).subtype).toContinuousLinearMap
  let l : Matrix (e.idx n) (e.idx n) ℂ →L[ℂ] (e.idx n → ℂ) :=
    ((LinearMap.applyₗ v).comp Matrix.toLin'.toLinearMap).toContinuousLinearMap
  let f := l ∘ exp ∘ p
  have s : HasStrictFDerivAt f (l.comp p) 0 :=
    l.hasStrictFDerivAt.comp 0
      (((map_zero p).symm ▸ MExp.strict_zero ℂ).comp 0 p.hasStrictFDerivAt)
  have e1 : (l.comp p).range = (tangent G).map (launch e v) := by
    change ((launch e v).comp (tangent G).subtype).range = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← e1]
  obtain ⟨a,ha⟩ := interior_proj s
  refine ⟨a, ha.mono (interior_mono ?_)⟩
  rintro _ ⟨y,rfl⟩
  refine ⟨⟨_,cexp_mem h y.prop⟩,?_⟩
  change ((e.eval (cexp y.val)).val *ᵥ v) ∘ a = _
  rw [eval_cexp]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
