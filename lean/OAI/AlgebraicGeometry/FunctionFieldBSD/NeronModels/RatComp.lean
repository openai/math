module
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-! Connected component of a rational point. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Components

open ConnectedComponents

-- from OAI.NumberTheory.Transcendence.MixedTate.Nori.Component (extracted to avoid imports)
theorem finite_cc (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    Finite (ConnectedComponents X) := by
  obtain ⟨g,hg⟩ := (surjective_coe (α := X)).hasRightInverse
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  refine Finite.of_injective
    (fun i => (⟨_,irreducibleComponent_mem_irreducibleComponents (g i)⟩ : irreducibleComponents X))
    (fun i j h => ?_)
  have he : irreducibleComponent (g i) = irreducibleComponent (g j) := congrArg Subtype.val h
  rw [← hg i, ← hg j, coe_eq_coe']
  have hi : IsIrreducible (irreducibleComponent (g j)) :=
    (irreducibleComponent_mem_irreducibleComponents (g j)).1
  exact hi.isConnected.isPreconnected.subset_connectedComponent
    mem_irreducibleComponent (by rw [← he]; exact mem_irreducibleComponent)


lemma discrete_cc (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    DiscreteTopology (ConnectedComponents X) := by
  have := finite_cc X
  have : T1Space (ConnectedComponents X) := by
    refine ⟨fun i => isQuotientMap_coe.isClosed_preimage.mp ?_⟩
    obtain ⟨x,rfl⟩ := surjective_coe i
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  infer_instance

end OAI.AlgebraicGeometry.FunctionFieldBSD.Components

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.AlgebraicGeometry.FunctionFieldBSD.Components

variable {k : Type} [Field k] {G : AGp (Sp k)}

def ratComp (x : G.ratPt) : ConnectedComponents G.alg.X :=
  ConnectedComponents.mk x.val.support

variable {x y : G.ratPt}

lemma ratComp_add_right (h : ratComp x = ratComp y) (a : G.ratPt) :
    ratComp (x+a) = ratComp (y+a) := by
  have e := congrArg (G.ratTranslation a).hom.continuous.connectedComponentsMap h
  change ConnectedComponents.mk ((G.ratTranslation a).hom x.val.support) =
    ConnectedComponents.mk ((G.ratTranslation a).hom y.val.support) at e
  rw [ratTranslation_support,ratTranslation_support,ratMap_id] at e
  exact e

def connSub (G : AGp (Sp k)) : AddSubgroup G.ratPt where
  carrier := {x | ratComp x = ratComp 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := (ratComp_add_right hx y).trans (by rw [zero_add]; exact hy)
  neg_mem' {x} h := by simpa using (ratComp_add_right h (-x)).symm

lemma sub_connSub_iff :
    x - y ∈ G.connSub ↔ ratComp x = ratComp y := by
  change ratComp _ = _ ↔ _
  exact ⟨fun h => by simpa using ratComp_add_right h y,
    fun h => by simpa [sub_eq_add_neg] using ratComp_add_right h (-y)⟩

lemma finite_connQuot (G : AGp (Sp k)) : Finite (G.ratPt ⧸ G.connSub) := by
  have := finite_cc G.alg.X
  obtain ⟨f,hf⟩ := (QuotientAddGroup.mk'_surjective G.connSub).hasRightInverse
  refine Finite.of_injective (ratComp ∘ f) fun i j h => ?_
  rw [← hf i, ← hf j]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (sub_connSub_iff.mpr h)

lemma surj_ratComp [IsAlgClosed k] (G : AGp (Sp k)) :
    Function.Surjective (ratComp (G := G)) := by
  intro c
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe c
  have := discrete_cc G.alg.X
  exact G.exists_rat_mem ⟨x,hx⟩ ((isOpen_discrete ({c} : Set _)).preimage
    ConnectedComponents.continuous_coe).isLocallyClosed

lemma connected_of_rat_divisible [IsAlgClosed k]
    (h : ∀ n : ℕ, n ≠ 0 → Function.Surjective (fun x : G.ratPt => n • x)) :
    ConnectedSpace G.alg.X := by
  have := finite_connQuot G
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨(0 : G.ratPt).val.support, Set.eq_univ_of_forall fun x => ?_⟩
  obtain ⟨a,ha⟩ := surj_ratComp G (ConnectedComponents.mk x)
  obtain ⟨b,rfl⟩ := h G.connSub.index (Nat.card_pos (α := G.ratPt ⧸ G.connSub)).ne' a
  exact ConnectedComponents.coe_eq_coe'.mp
    (ha.symm.trans (show _ = ratComp (0 : G.ratPt) from G.connSub.nsmul_index_mem b))

end OAI.NumberTheory.Transcendence.AGp
