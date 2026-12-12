module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.RootTangents
import OAI.Analysis.AnalyticRank

/-!
# Retraction onto a level set

Uses the analytic constant-rank theorem of OAI.LinearAlgebra.Matrix (see
there for alternatives and credits). We also package it on a root chart.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open OAI.NumberTheory.Transcendence

open ReturnEstimates Filter _root_.Topology Module Set

variable {ι : Type} [Fintype ι] {x : ι → ℂ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem level_retract {f : (ι → ℂ) → E} (a : AnalyticAt ℂ f x)
    (h : ∀ᶠ y in 𝓝 x, finrank ℂ (fderiv ℂ f y).range = finrank ℂ (fderiv ℂ f x).range) :
    ∃ l : (ι → ℂ) → (ι → ℂ), AnalyticAt ℂ l x ∧ l x = x ∧
      (∀ᶠ y in 𝓝 x, f (l y) = f x) ∧
      (∀ᶠ y in 𝓝 x, f y = f x → l y = y) ∧
      ∀ v, fderiv ℂ f x v = 0 → fderiv ℂ l x v = v := by
  obtain ⟨p,d,j,g,ae,ag,left,-,eq⟩ := OAI.Analysis.AnalyticRank.exists_rank_chart a h
  let π : (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    (LinearMap.funLeft ℂ ℂ j).toContinuousLinearMap
  let s := p ∘ f
  let u y := (s x, π y)
  have hu : AnalyticAt ℂ u x := analyticAt_const.prod (π.analyticAt x)
  change AnalyticAt ℂ g (u x) at ag
  refine ⟨_,ag.comp hu,left.self_of_nhds, ?_, ?_, ?_⟩
  · filter_upwards [hu.continuousAt.eventually eq] with y hy
    exact hy.trans (congrArg f left.self_of_nhds)
  · filter_upwards [left] with y hy e
    rw [e] at hy
    exact hy
  · intro v hv
    have ds := p.hasFDerivAt.comp x a.differentiableAt.hasFDerivAt
    have dg := ag.differentiableAt.hasFDerivAt
    have de := dg.comp x (f := fun y => (s y, π y)) (ds.prodMk π.hasFDerivAt)
    have dl := dg.comp x ((hasFDerivAt_const (s x) x).prodMk π.hasFDerivAt)
    have ev := DFunLike.congr_fun
      (de.unique ((hasFDerivAt_id x).congr_of_eventuallyEq left)) v
    change fderiv ℂ g _ (p (fderiv ℂ f x v), π v) = v at ev
    rw [hv, map_zero] at ev
    change HasFDerivAt (g ∘ u) _ _ at dl
    rw [dl.fderiv]
    exact ev

theorem root_retract {r : Root ι} (hx : x ∈ r.base)
    {f : (ι → ℂ) → E} {d : (ι → ℂ) → (ι → ℂ) →L[ℂ] E}
    (a : ∀ᶠ y in 𝓝[r.base] x, ∀ s, r.Stem y s →
      AnalyticAt ℂ (f ∘ s) (r.param y) ∧
      HasFDerivAt (f ∘ s) ((d y).comp (fderiv ℂ s (r.param y))) (r.param y))
    (h : ∀ᶠ y in 𝓝[r.base] x, finrank ℂ ((r.tan y).map (d y).toLinearMap) =
      finrank ℂ ((r.tan x).map (d x).toLinearMap)) :
    ∃ l : (ι → ℂ) → (ι → ℂ), AnalyticAt ℂ l x ∧ l x = x ∧
      Tendsto l (𝓝 x) (𝓝[r.base] x) ∧
      (∀ᶠ y in 𝓝 x, f (l y) = f x) ∧
      (∀ᶠ y in 𝓝[r.base] x, f y = f x → l y = y) ∧
      ∀ v ∈ r.tan x, d x v = 0 → fderiv ℂ l x v = v := by
  obtain ⟨s,hs⟩ := r.exists_stem hx
  obtain ⟨as',ds⟩ := a.self_of_nhdsWithin hx s hs
  have rank : ∀ᶠ y in 𝓝[r.base] x,
      finrank ℂ (fderiv ℂ (f ∘ s) (r.param y)).range =
        finrank ℂ ((r.tan x).map (d x).toLinearMap) := by
    filter_upwards [h,a,hs.eventually_stem] with y he ha hy
    rw [← he, (ha s hy).2.fderiv, ← hy.range_fderiv]
    exact congrArg (fun Z : Submodule ℂ E => finrank ℂ Z) (LinearMap.range_comp ..)
  obtain ⟨l,al,e,eq,id,fix⟩ := level_retract as' (by
    filter_upwards [hs.tendsto.eventually rank,hs.right] with z hz hr
    rw [hr] at hz
    exact hz.trans (rank.self_of_nhdsWithin hx).symm)
  have ag : AnalyticAt ℂ s ((l ∘ r.paramL) x) := by
    change AnalyticAt ℂ s (l (r.param x)); rw [e]; exact hs.analytic
  have al' : AnalyticAt ℂ l (r.paramL x) := al
  refine ⟨s ∘ l ∘ r.param, ag.comp (al'.comp (r.paramL.analyticAt x)),
    (congrArg s e).trans hs.center, hs.tendsto.comp ?_, ?_, ?_, ?_⟩
  · have tl : Tendsto l _ (𝓝 (r.param x)) :=
      al.continuousAt.trans (le_of_eq (congrArg nhds e))
    exact tl.comp (r.paramL.continuous.tendsto x)
  · filter_upwards [(r.paramL.continuous.tendsto x).eventually eq] with y hy
    exact hy.trans (congrArg f hs.center)
  · filter_upwards [hs.left,r.param_tendsto.eventually id] with y hy he hf
    exact (congrArg s (he (((congrArg f hy).trans hf).trans (congrArg f hs.center).symm))).trans hy

  · intro v hv he
    have k := fix (r.param v) (by
      rw [ds.fderiv,ContinuousLinearMap.comp_apply, hs.fderiv_param hv,he])
    have j := ag.differentiableAt.hasFDerivAt.comp x
      (al'.differentiableAt.hasFDerivAt.comp x r.paramL.hasFDerivAt)
    change HasFDerivAt (s ∘ l ∘ r.param) _ _ at j
    rw [j.fderiv]
    change fderiv ℂ s (l (r.param x)) (fderiv ℂ l (r.param x) (r.param v)) = _
    rw [k,e,hs.fderiv_param hv]

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
