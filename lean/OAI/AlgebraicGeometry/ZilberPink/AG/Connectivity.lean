module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Components
public import OAI.AlgebraicGeometry.ZilberPink.AG.Subtype
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity

/-!
# Connectivity and analytic closure
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory hiding IsConnected IsPreconnected
open _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X : Type} [Var X] {s : Set X}

lemma ZK.closure_eq (h : ZK s) : closure s = zcl s := by
  let t : Set (model X).ratPt := {x | x.val.support ∈ sch s}
  have ht : closure t = {x | x.val.support ∈ closure (sch s)} :=
    (model X).π.closure_anSupport_locallyConstructible _ h.sch_constr.isLocallyConstructible
  have e : pointsHomeo X ⁻¹' t = s := h.preimage_sch
  conv_lhs => rw [← e, ← Homeomorph.preimage_closure, ht, closure_sch h]
  exact preimage_schClosure

lemma ZK.zc (h : ZK s) (hs : IsClosed s) : ZC s := by
  rw [← hs.closure_eq,h.closure_eq]
  exact zc_zcl

lemma ZK.zo (h : ZK s) (hs : IsOpen s) : ZO s := by
  rw [← compl_compl s]
  exact (h.compl.zc hs.isClosed_compl).compl

lemma connectedSpace_iff : ConnectedSpace X ↔ ConnectedSpace (model X).X :=
  (pointsHomeo X).connectedSpace_iff.trans ((model X).connected_complex_pt_iff _)

lemma ZI.connectedSpace (h : ZI (univ : Set X)) : ConnectedSpace X := by
  rw [connectedSpace_iff]
  have : IrreducibleSpace (model X).X := by
    rw [irreducibleSpace_def]
    change IsIrreducible (univ : Set (model X).X)
    rwa [← sch_univ, isIrreducible_sch zk_univ]
  infer_instance

lemma ZI.connected_of_zlc (h : ZI s) (hs : ZLC s) : IsConnected s := by
  have := Fact.mk hs
  rw [isConnected_iff_connectedSpace]
  apply ZI.connectedSpace
  rwa [← imm_val.zi_image_iff, image_univ, Subtype.range_val]

lemma zc_of_component_stable (h : ∀ x ∈ s, connectedComponent x ⊆ s) : ZC s := by
  let I := {t : Set X | Comp univ t} ∩ {t | t ⊆ s}
  have hI : I.Finite := (finite_comp univ).inter_of_left _
  have e : (⋃ t ∈ I, t) = s := by
    refine (iUnion₂_subset fun t ht => ht.2).antisymm ?_
    intro x hx
    obtain ⟨t,ht,hxt⟩ := exists_mem_comp (mem_univ x)
    have c := ht.zi.connected_of_zlc (ht.zlc zlc_univ)
    exact mem_biUnion (show t ∈ I from
      ⟨ht, (c.2.subset_connectedComponent hxt).trans (h _ hx)⟩) hxt
  rw [← e]
  exact zc_biUnion hI fun _ ht => (show Comp _ _ from ht.1).zc zc_univ

lemma zc_connectedComponent (x : X) : ZC (connectedComponent x) :=
  zc_of_component_stable fun _ hy => (connectedComponent_eq hy).symm.subset

lemma zo_connectedComponent (x : X) : ZO (connectedComponent x) := by
  rw [← compl_compl (connectedComponent x)]
  apply ZC.compl
  apply zc_of_component_stable
  intro y hy z hz hz'
  apply hy
  rw [connectedComponent_eq hz', ← connectedComponent_eq hz]
  exact mem_connectedComponent

instance (x : X) : Fact (ZLC (connectedComponent x)) := ⟨(zc_connectedComponent x).zlc⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
