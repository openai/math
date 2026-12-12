module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Projection
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Proper
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
public import OAI.AlgebraicGeometry.ZilberPink.AG.StalkCriterion

/-!
# IntegralNeat quotient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Analytic AG Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped PointedDomain
namespace PointedDomain.IntegralNeat
variable {m : PointedDomain} {K : m.Level} (k : m.IntegralNeat K) (s : System)
include k

theorem cover : IsCoveringMap (m.proj s K) := by
  have := m.t2
  have := m.locCompact
  have := m.continuous_act
  have := m.proper k.centerless K
  have := k.cancel
  refine IsQuotientCoveringMap.isCoveringMap _ (m.deck K) ?_
  apply (m.proj_quotient s K).isQuotientMap.isQuotientCoveringMap_of_properlyDiscontinuousSMul
  intro x y
  exact eq_comm.trans (m.proj_deck s K y x)

lemma stalk (x : m.dom) :
    SmoothPt (m.proj s K x) ∧ HolIsoAt (Subtype.val ∘ m.proj s K) x := by
  let S := s.S m.D K
  have z := zo_connectedComponent (S.proj 1 m.p)
  have h : IsLocalHomeomorphOn (S.proj 1) {x.val} := by
    rw [← image_singleton]
    apply IsLocalHomeomorphOn.of_comp_right _
      m.component_emb.isLocalHomeomorph.isLocalHomeomorphOn
    exact ((z.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph).comp
      (k.cover s).isLocalHomeomorph).isLocalHomeomorphOn
  have := m.D.manifold
  obtain ⟨a,b⟩ := smoothPt_of_bijective_stalk (f := S.proj 1)
    (hasDim_cdim x.val) (S.hol _ _) (S.stalk _ _ h)
  exact ⟨z.openImm_val.smoothPt_iff.mpr a,
    b.comp (HolIsoAt.subtype_val (p := x) ((m.D.component_open _).mem_nhds x.property))⟩

theorem smooth : _root_.AlgebraicGeometry.Smooth (model (m.Base s K)).π := by
  refine smooth_iff.mpr fun y => ?_
  obtain ⟨x,rfl⟩ := m.proj_surj s K y
  exact (k.stalk s x).1

theorem inv (x) : ∃ i : m.Base s K → m.dom, HolAt i (m.proj s K x) ∧
    ∀ᶠ y in 𝓝 x, i (m.proj s K y) = y := by
  obtain ⟨g,h,l,-⟩ := (k.stalk s x).2.exists_inverse
  rw [Function.comp_apply] at h
  exact ⟨g ∘ Subtype.val,h.comp regAt_subtype_val,l⟩
