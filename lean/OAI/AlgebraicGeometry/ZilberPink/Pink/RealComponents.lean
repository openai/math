module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AnalyticSubgroups
public import OAI.NumberTheory.Transcendence.Groups.Arith.VLe
import OAI.NumberTheory.Transcendence.Exponential.Flow.IntegralComponents
import OAI.NumberTheory.Transcendence.Exponential.Flow.GradeComplex
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Eff.DNF

/-!
# Real points virtually warm
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
open OAI.NumberTheory.Transcendence.Exponential.Flow Bridge

theorem few (G : QGrp) : VLe (G.pts ℝ) (warm (G.pts ℝ)) := by
  have := Effective.EffQE.assemblyStep
  have := Effective.DNF.assemblyStepQE
  have := Geo.SATopology.assemblyStep
  have h := (IntegralComponentComparison.of_hypotheses G.sub
    ((bridgeEquations _).2.mpr ⟨G.closed,G.rational⟩)).1
  rw [realCC, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective Subtype.val_injective] at h
  let H := realPoints G.sub
  let i : GL G.n ℝ →* GL G.n ℂ := GeneralLinearGroup.map (algebraMap ℝ ℂ)
  let f : H →* G := (i.comp H.subtype).codRestrict _ (fun x => x.property)
  let j : H →* G.pts ℝ := f.codRestrict _ (fun x => ⟨x.val,rfl⟩)
  have c : Continuous j := by
    have ci : Continuous i := by
      apply Units.continuous_map
      exact continuous_matrix fun i j => Complex.continuous_ofReal.comp (continuous_apply_apply i j)
    exact ((ci.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have v : VLe ⊤ (Subgroup.connectedComponentOfOne H) :=
    (Subgroup.relIndex_top_right _).trans_ne h.index_ne_zero
  refine ((v.map f).trans_le' ?_).trans_le ?_
  · rintro g ⟨x,hx⟩
    exact ⟨⟨x,show i x ∈ G.sub from (show i x = g.val from hx).symm ▸ g.property⟩,trivial,Subtype.ext hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply (mem_warm _ (j x)).mpr
    simpa using c.image_connectedComponent_subset 1 ⟨x,hx,rfl⟩
