module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-!
# Realizing an open in QP
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


namespace QP

/-- The map `j` realizes the open subscheme `V`. -/
structure Realizes (V : X.space.OpenSub) (j : Y ⟶ X) : Prop where
  mono : Mono j.hom
  range {S : Type} [CommRing S] {a : R →+* S} (x : X.space.pt a) :
    x ∈ Set.range (j.hom.app a) ↔ V.contains x

lemma mono (j : Y ⟶ X) (h : Mono j.hom) : Mono j :=
  ⟨fun _ _ e => hom_ext ((cancel_mono j.hom).mp (congrArg Hom.hom e))⟩

namespace Realizes

variable {V : X.space.OpenSub} {j : Y ⟶ X} (h : Realizes V j)

include h

lemma mono' : Mono j := QP.mono j h.mono

lemma injective : Function.Injective (j.hom.app a) :=
  (Sch.mono_iff_app _).mp h.mono _

lemma contains (y : Y.space.pt a) : V.contains (j.hom.app a y) :=
  (h.range _).mp ⟨y,rfl⟩

lemma bc (a : R →+* S) : Realizes (V.bc a) (j.bc a) where
  mono := (Sch.mono_iff_app _).mpr fun b => h.injective (a := b.comp a)
  range _ := h.range _


@[instance_reducible]
def preimage {x : X.space.pt a} (hx : V.contains x) : Y.space.pt a :=
  ((h.range x).mpr hx).choose

@[simp]
lemma app_preimage {x : X.space.pt a} (hx : V.contains x) :
    j.hom.app a (h.preimage hx) = x := ((h.range x).mpr hx).choose_spec

variable (u : Z ⟶ X)
  (hu : ∀ {S} [CommRing S] {a : R →+* S} (z : Z.space.pt a), V.contains (u.hom.app a z))

@[instance_reducible]
def lift (hu : ∀ {S} [CommRing S] {a : R →+* S} (z : Z.space.pt a),
    V.contains (u.hom.app a z)) : Z ⟶ Y :=
  ⟨⟨fun _ z => h.preimage (hu z), fun i w z => h.injective (by
    rw [j.hom.naturality, app_preimage, app_preimage, u.hom.naturality])⟩⟩

@[reassoc (attr := simp)]
lemma lift_comp : h.lift u hu ≫ j = u :=
  hom_ext (Sch.hom_ext fun _ _ => h.app_preimage (hu _))

@[instance_reducible]
def iso {i : Z ⟶ X} (g : Realizes V i) : Y ≅ Z where
  hom := g.lift j h.contains
  inv := h.lift i g.contains
  hom_inv_id := by have := h.mono'; rw [← cancel_mono j]; simp
  inv_hom_id := by have := g.mono'; rw [← cancel_mono i]; simp

@[reassoc (attr := simp)]
lemma iso_comp {i : Z ⟶ X} (g : Realizes V i) : (h.iso g).hom ≫ i = j := g.lift_comp j h.contains


lemma prop (P : MorphismProperty Scheme) [P.RespectsIso] :
    P j.hom.scheme.left ↔ P V.ι.scheme.left := by
  let v := V.lift j.hom h.contains
  have : IsIso v.scheme.left := (Sch.isIso_scheme_iff _).mpr ((Sch.isIso_iff_app _).mpr fun _ =>
    ⟨fun _ _ e => h.injective (congrArg Subtype.val e),fun x =>
      ⟨h.preimage x.property,Subtype.ext (h.app_preimage x.property)⟩⟩)
  rw [show j.hom = v ≫ V.ι from rfl, Sch.scheme_comp, Over.comp_left]
  exact P.cancel_left_of_respectsIso _ _

lemma isOpen : IsOpenImmersion j.hom.scheme.left :=
  (h.prop _).mpr inferInstance

lemma qc : QuasiCompact V.ι.scheme.left := (h.prop _).mp j.qc

lemma range_scheme : Set.range j.hom.scheme.left = (V.opens : Set X.space.scheme.left) := by
  have := h.isOpen
  ext p
  obtain ⟨_,_,_,x,rfl⟩ := Sch.exists_support_field p
  exact (j.hom.range_app_local x).symm.trans ((h.range x).trans (V.contains_local x))

variable {u}
lemma of_pb {p : W ⟶ Y} {q : W ⟶ Z} (sq : PB p q j u) :
    Realizes (V.pull u.hom) q where
  mono := by have := h.mono; exact sq.pb.mono_snd_of_mono
  range z := by
    change _ ↔ V.contains _
    rw [← h.range]
    constructor
    · rintro ⟨w,rfl⟩; exact ⟨p.hom.app _ w, congr($(sq.w).app _ w)⟩
    · rintro ⟨y,hy⟩; obtain ⟨w,_,hw⟩ := sq.lift y z hy; exact ⟨w,hw⟩


lemma pb {p : W ⟶ Y} {q : W ⟶ Z} (g : Realizes (V.pull u.hom) q)
    (w : p ≫ j = q ≫ u) : PB p q j u where
  w := congrArg Hom.hom w
  ext _ e := g.injective e
  lift y z e := by
    obtain ⟨r,rfl⟩ := (g.range z).mpr ((h.range _).mp ⟨y,e⟩)
    exact ⟨r,h.injective (Eq.trans congr($(w).hom.app _ r) e.symm),rfl⟩

lemma of_iso (e : Z ≅ Y) : Realizes V (e.hom ≫ j) where
  mono := by rw [comp_hom]; have := h.mono; infer_instance
  range x := by
    rw [← h.range]
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨e.hom.hom.app _ z,rfl⟩
    · rintro ⟨y,rfl⟩; exact ⟨e.inv.hom.app _ y, congr($(e.inv_hom_id_assoc j).hom.app _ y)⟩

lemma unique {V' : X.space.OpenSub} (g : Realizes V' j) : V = V' :=
  Sch.OpenSub.ext fun x => (h.range x).symm.trans (g.range x)

end Realizes

lemma realizes_incl (V : X.space.OpenSub) (h : QuasiCompact V.ι.scheme.left) :
    Realizes V (X.incl V h) where
  mono := (Sch.mono_iff_app _).mpr fun _ => Subtype.val_injective
  range x := ⟨by rintro ⟨x,rfl⟩; exact x.property, fun hx => ⟨⟨_,hx⟩,rfl⟩⟩


lemma realizes_id (X : QP R) : Realizes ⊤ (𝟙 X : X ⟶ X) where
  mono := by rw [id_hom]; infer_instance
  range x := ⟨fun _ => by simp, fun _ => ⟨_,rfl⟩⟩

lemma realizes_of_range (V : X.space.OpenSub) (j : Y ⟶ X)
    [IsOpenImmersion j.hom.scheme.left]
    (h : Set.range j.hom.scheme.left = (V.opens : Set X.space.scheme.left)) :
    Realizes V j where
  mono := (Sch.mono_scheme_iff _).mp inferInstance
  range x := by rw [Sch.NatHom.range_app_of_open, h, V.contains_iff]

/-- Image open, strict BC. -/
@[instance_reducible]
def Hom.openRange (j : Y ⟶ X) [IsOpenImmersion j.hom.scheme.left] : X.space.OpenSub where
  contains x := x ∈ Set.range (j.hom.app _)
  definesOpen := ⟨j.hom.scheme.left.opensRange, j.hom.range_app_of_open⟩

lemma Hom.realizes (j : Y ⟶ X) [IsOpenImmersion j.hom.scheme.left] :
    Realizes j.openRange j where
  mono := (Sch.mono_scheme_iff _).mp inferInstance
  range _ := .rfl

lemma realizes_of_field (V : X.space.OpenSub) (j : Y ⟶ X)
    [IsOpenImmersion j.hom.scheme.left]
    (h : ∀ {k} [Field k] {e : R →+* k} (x : X.space.pt e),
      x ∈ Set.range (j.hom.app _) ↔ V.contains x) :
    Realizes V j := by
  apply realizes_of_range
  ext p
  obtain ⟨_,_,_,x,rfl⟩ := Sch.exists_support_field p
  exact (j.hom.range_app_local x).symm.trans ((h x).trans (V.contains_local x))

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
