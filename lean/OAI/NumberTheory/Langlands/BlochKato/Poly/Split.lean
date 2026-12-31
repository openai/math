module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Common
public import OAI.NumberTheory.Langlands.BlochKato.Order

import OAI.NumberTheory.Langlands.BlochKato.Poly.Change
import OAI.NumberTheory.Langlands.BlochKato.Poly.View.ViewExist
import OAI.NumberTheory.Langlands.BlochKato.Poly.Eval
import OAI.NumberTheory.Langlands.Representation.Stationary
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-! # Local computation of multiplicities -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Langlands

open scoped TensorProduct

lemma Model.admissible_of_map {k l G : Type} [Field k] [Field l] [Group G] [TopologicalSpace G]
    {X : Model k G} {i : k →+* l} {Y : Model l G}
    (e : (X.map i).Iso Y) (h : Y.ρ.Admissible) : X.ρ.Admissible := by
  let := i.toAlgebra
  obtain ⟨e⟩ := e
  intro S hS
  have := h S hS
  let d : (((X.baseChange l).ρ).along S.subtype).Equiv (Y.ρ.along S.subtype) :=
    .mk e.toLinearEquiv fun g => e.isIntertwining' g
  let b := Module.Free.chooseBasis k (X.ρ.fixed S)
  let c : Module.Basis _ l (Y.ρ.fixed S) :=
    (b.baseChange l).map (X.ρ.extendFixed l S ≪≫ₗ d.restrictToInvariants)
  have := Module.Finite.finite_basis c
  exact Module.Finite.of_basis b

namespace Family

open Analysis.Langlands

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

variable [PeriodRings] {Y : Family E F H}

omit [PeriodRings] in
lemma atPlace (v : FinPlace E) : ∃ x : View E, x.v = v := by
  let σ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨x,h,_⟩ := View.through v σ.toRingHom
  exact ⟨x,h⟩

lemma Healthy.continuous_down (h : Y.Healthy) (v) : (down (Y.M v)).IsContinuous := by
  obtain ⟨x,rfl⟩ := atPlace v
  let := normedAlgebraOfIsometry _ x.τ.2
  exact (FRep.isContinuous_baseChange_iff (l := QpBar x.v.p.val)
    x.τ.2.isEmbedding.isInducing).mp (h.geometric x).isContinuous

lemma Healthy.continuous [TopologicalSpace H] [DiscreteTopology H]
    (h : Y.Healthy) (v) : (Y.M v).IsContinuous := by
  intro t f
  refine continuous_prod_of_discrete_left.mpr ?_
  intro j
  simp_rw [together]
  exact h.continuous_down v t (f ∘ₗ (act (Y.M v) j).toLinearMap)

lemma Healthy.split_iso (h : Y.Healthy) (x : View E) :
    ((Y.shadows x.v).map x.τ.val).Iso (tower x.v.p.val (Y.split x)) := by
  let := normedAlgebraOfIsometry _ x.τ.2
  have : IsScalarTower ℚ_[x.v.p.val] x.v.Comp (QpBar x.v.p.val) := by
    apply IsScalarTower.of_algebraMap_eq'
    apply DFunLike.coe_injective
    apply (Padic.denseRange_ratCast x.v.p.val).equalizer (continuous_algebraMap _ _)
      ((continuous_algebraMap _ _).comp (continuous_algebraMap _ _))
    exact funext fun q => by simp
  have : IsAlgClosure x.v.Comp (QpBar x.v.p.val) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[x.v.p.val]) _⟩
  exact tower_baseChange (QpBar x.v.p.val) _ x.v.p.val (h.continuous_down x.v)

variable [TopologicalSpace H] [DiscreteTopology H]

lemma Healthy.sound (h : Y.Healthy)
    (ha : ∀ x : View E, ((Y.S x).selmerTower x.v.p.val ∅).Admissible)
    (v : FinPlace E) : (Y.shadows v).Sound := by
  obtain ⟨x,rfl⟩ := atPlace v
  exact ⟨smooth_tower _ _, Model.admissible_of_map (h.split_iso x)
    (admissible_tower _ _ (ha x))⟩

omit [PeriodRings] [NumberField F] in
lemma openKer_transfer (x : View E) {χ : FRep ℂ (H × AbsGal F)} (h : χ.OpenKer) :
    (down (transferRep x χ)).OpenKer :=
  (h.map _).comp _ (continuous_const.prodMk continuous_id)

lemma Healthy.mult [Finite H] (h : Y.Healthy) (x : View E)
    {χ : FRep ℂ (H × AbsGal F)} (hχ : χ.OpenKer) :
    Y.shadows.mult x χ = (Y.twist x χ).hSelmer ∅ := by
  let τ := transferRep x χ
  let S := tower x.v.p.val (Y.split x)
  obtain ⟨d⟩ : χ.Iso (τ.map x.ι.toRingHom) := by
    refine ((χ.map_map ..).trans ?_).symm
    have : x.ι.toRingHom.comp x.ι.symm.toRingHom = RingHom.id ℂ :=
      RingHom.ext x.ι.apply_symm_apply
    rw [this]
    exact χ.map_id

  calc
    _ = (S.map x.ι.toRingHom).mult χ :=
      (((Y.shadows x.v).map_map ..).symm.trans ((h.split_iso x).map _)).mult _
    _ = (S.map x.ι.toRingHom).mult (τ.map x.ι.toRingHom) :=
      ((S.map x.ι.toRingHom).ρ.homFromCongr d).finrank_eq
    _ = S.mult τ := S.mult_map _ _
    _ = _ := (LinearEquiv.ofBijective _
      (evalMap_bijective _ (Y.split x) (openKer_transfer x hχ))).symm.finrank_eq

end Family
end OAI.NumberTheory.Langlands.BlochKato.Poly
