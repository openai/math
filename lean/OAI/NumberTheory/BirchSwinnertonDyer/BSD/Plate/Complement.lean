/-
Credits below for short Mathlib adaptations. Notices are for source files only
(not authors of this file); license copy: `LICENSE` at the repository root.

`constructible_compact` adapts a proof fragment (with changes) from
Mathlib.Topology.Constructible as noted in situ:

Copyright (c) 2024 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image

/-!
# Complements of closed subobjects in QP
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


open Topology Sch

lemma GeoOps.constructible_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {s : Set X} (hs : IsConstructible s) : IsCompact s := by
  -- As in Mathlib.Topology.Constructible, induction_of_isTopologicalBasis.
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun _ hs _ ht => ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun _ hs _ ht => ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff _ hu _ hv => exact hu.2.isCompact.diff hv.1
  | sup _ _ _ _ h g => exact h.union g

namespace QP

lemma Hom.constructible_range (i : Y ⟶ X) : IsConstructible (Set.range i.hom.scheme.left) := by
  rw [← Set.image_univ]
  exact i.hom.scheme.left.isConstructible_image .univ

structure Complement (i : Y ⟶ X) (j : Z ⟶ X) : Prop where
  closed : IsClosedImmersion i.hom.scheme.left
  opened : IsOpenImmersion j.hom.scheme.left
  field {k : Type} [Field k] {e : R →+* k} (x : X.space.pt e) :
    x ∈ Set.range (j.hom.app e) ↔ x ∉ Set.range (i.hom.app e)


namespace Hom

variable (i : Y ⟶ X) [cl : IsClosedImmersion i.hom.scheme.left]

lemma field_range (x : X.space.pt e) :
    x ∈ Set.range (i.hom.app e) ↔ X.space.support x ∈ Set.range i.hom.scheme.left :=
  range_app_field i.hom x

/-- Open complement, strict BC. -/
@[instance_reducible]
def outsideOpen : X.space.OpenSub where
  contains {S} _ _ x := ∀ {k} [Field k] (a : S →+* k), X.space.map a rfl x ∉ Set.range (i.hom.app _)
  definesOpen := by
    refine ⟨⟨_,cl.isClosedEmbedding.isClosed_range.isOpen_compl⟩,fun x => ?_⟩
    rw [← GeoOps.probe_field]
    simp only [field_range]
    rfl

lemma opens_outsideOpen :
    (i.outsideOpen.opens : Set X.space.scheme.left) = (Set.range i.hom.scheme.left)ᶜ := by
  apply congrArg (fun V : X.space.scheme.left.Opens => (V : Set X.space.scheme.left))
    (a₂ := ⟨_,cl.isClosedEmbedding.isClosed_range.isOpen_compl⟩)
  apply OpenSub.opens_eq
  intro S _ a x
  rw [← GeoOps.probe_field]
  simp only [outsideOpen,field_range]
  rfl

lemma field_outsideOpen (x : X.space.pt e) :
    i.outsideOpen.contains x ↔ x ∉ Set.range (i.hom.app e) := by
  rw [OpenSub.contains_local, ← SetLike.mem_coe, opens_outsideOpen, Set.mem_compl_iff, field_range]


instance outsideOpen_qc : QuasiCompact i.outsideOpen.ι.scheme.left := by
  rw [QP.open_qc_iff, opens_outsideOpen]
  exact GeoOps.constructible_compact i.constructible_range.compl

@[instance_reducible]
def outside : QP R := X.onOpen i.outsideOpen inferInstance

@[instance_reducible]
def outsideι : i.outside ⟶ X := X.incl _ _

lemma outside_realizes : Realizes i.outsideOpen i.outsideι := realizes_incl _ _

instance : IsOpenImmersion i.outsideι.hom.scheme.left := i.outside_realizes.isOpen

lemma outside_spec : Complement i i.outsideι :=
  ⟨cl,inferInstance,fun x => (i.outside_realizes.range x).trans (i.field_outsideOpen x)⟩

lemma outside_bc (a : R →+* S) [IsClosedImmersion (i.bc a).hom.scheme.left] :
    i.outsideι.bc a = (i.bc a).outsideι := rfl

end Hom


namespace Complement

variable {i : Y ⟶ X} {j : Z ⟶ X}

lemma realizes_iff [cl : IsClosedImmersion i.hom.scheme.left] :
    Complement i j ↔ Realizes i.outsideOpen j := by
  constructor
  · intro h
    have := h.opened
    exact realizes_of_field _ _ (fun x => (h.field x).trans (i.field_outsideOpen x).symm)
  · exact fun h => ⟨cl,h.isOpen,fun x => (h.range x).trans (i.field_outsideOpen x)⟩

lemma realizes (h : Complement i j) :
    letI := h.closed
    Realizes i.outsideOpen j := by
  have := h.closed; exact realizes_iff.mp h

@[instance_reducible]
def iso {l : W ⟶ X} (h : Complement i j) (g : Complement i l) : Z ≅ W :=
  h.realizes.iso g.realizes

@[reassoc (attr := simp)]
lemma iso_comp {l : W ⟶ X} (h : Complement i j) (g : Complement i l) :
    (h.iso g).hom ≫ l = j := h.realizes.iso_comp g.realizes

lemma range (h : Complement i j) (x : X.space.pt a) :
    x ∈ Set.range (j.hom.app a) ↔
      ∀ {k} [Field k] (b : S →+* k), X.space.map b rfl x ∉ Set.range (i.hom.app _) :=
  h.realizes.range x

lemma range_scheme_iff [IsClosedImmersion i.hom.scheme.left] [IsOpenImmersion j.hom.scheme.left] :
    Complement i j ↔ Set.range j.hom.scheme.left = (Set.range i.hom.scheme.left)ᶜ := by
  rw [realizes_iff, ← i.opens_outsideOpen]
  exact ⟨Realizes.range_scheme,realizes_of_range _ _⟩


lemma range_scheme (h : Complement i j) :
    Set.range j.hom.scheme.left = (Set.range i.hom.scheme.left)ᶜ :=
  letI := h.closed
  letI := h.opened
  range_scheme_iff.mp h

lemma bc (h : Complement i j) (a : R →+* S) : Complement (i.bc a) (j.bc a) where
  closed := i.prop_bc _ h.closed a
  opened := j.prop_bc _ h.opened a
  field {_} _ {b} x := h.field (e := b.comp a) x

end Complement

section PB

variable {X' Y' Z' : QP R}
variable {i : Y ⟶ X} {j : Z ⟶ X} {i' : Y' ⟶ X'} {j' : Z' ⟶ X'}
variable {u : X' ⟶ X} {v : Y' ⟶ Y} {w : Z' ⟶ Z}

lemma PB.range (h : PB v i' i u) (x : X'.space.pt a) :
    x ∈ Set.range (i'.hom.app a) ↔ u.hom.app a x ∈ Set.range (i.hom.app a) := by
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨v.hom.app _ y, congr($(h.w).app _ y)⟩
  · rintro ⟨y,hy⟩; obtain ⟨z,_,hz⟩ := h.lift y x hy; exact ⟨z,hz⟩

lemma Complement.of_pb (h : Complement i j) (g : PB v i' i u) (l : PB w j' j u) :
    Complement i' j' where
  closed := g.prop _ h.closed
  opened := l.prop _ h.opened
  field x := by rw [l.range, g.range, h.field]


namespace Complement

variable (h : Complement i j) (h' : Complement i' j') (g : PB v i' i u)

include h' g

lemma realizes_pull :
    letI := h.closed
    Realizes (i.outsideOpen.pull u.hom) j' := by
  have := h.closed
  have := h'.opened
  refine realizes_of_field _ _ fun x => ?_
  exact (h'.field x).trans ((not_congr (g.range x)).trans (i.field_outsideOpen _).symm)

include h

lemma pb (comm : w ≫ j = j' ≫ u) : PB w j' j u :=
  h.realizes.pb (h.realizes_pull h' g) comm

@[instance_reducible]
def map : Z' ⟶ Z := h.realizes.lift (j' ≫ u) (h.realizes_pull h' g).contains

lemma map_comp : h.map h' g ≫ j = j' ≫ u :=
  h.realizes.lift_comp _ (h.realizes_pull h' g).contains

lemma map_pb : PB (h.map h' g) j' j u := h.pb h' g (h.map_comp ..)

end Complement
end PB

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
