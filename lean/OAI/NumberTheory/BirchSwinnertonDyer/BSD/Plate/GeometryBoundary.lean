module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Realizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CrossSmooth

/-!
# Boundaries in QP
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


/-- Strict normal crossings boundary. -/
structure Boundary (X : QP R) where
  I : Type
  [finite : Finite I]
  cut : I → Cut X.space
  cross : Cross cut

namespace Boundary

attribute [instance] finite

variable (D : Boundary X) (E : Boundary Y)

@[instance_reducible]
def bc (a : R →+* S) : Boundary (X.bc a) where
  I := D.I
  cut i := (D.cut i).bc a
  cross := D.cross.bc a

@[instance_reducible]
def openSub : X.space.OpenSub := Cut.away D.cut

def Good (x : X.space.pt a) := ∀ i, (D.cut i).Good x

@[simp]
lemma contains (x : X.space.pt a) : D.openSub.contains x ↔ D.Good x := .rfl

instance : IsAffineHom D.openSub.ι.scheme.left :=
  inferInstanceAs (IsAffineHom (Cut.away D.cut).ι.scheme.left)

abbrev Complement (j : Y ⟶ X) := QP.Realizes D.openSub j

@[instance_reducible]
def away : QP R := X.onOpen D.openSub inferInstance

@[instance_reducible]
def ι : D.away ⟶ X := X.incl D.openSub inferInstance

lemma complement : D.Complement D.ι := QP.realizes_incl _ _

namespace Complement

variable {D} {j : Y ⟶ X}

lemma good (h : D.Complement j) (y : Y.space.pt a) : D.Good (j.hom.app a y) :=
  h.contains y

lemma baseChange (h : D.Complement j) (a : R →+* S) : (D.bc a).Complement (j.bc a) := h.bc a


lemma affine (h : D.Complement j) : IsAffineHom j.hom.scheme.left :=
  (h.prop _).mpr inferInstance

lemma dense (h : D.Complement j) : IsSchemeTheoreticallyDominant j.hom.scheme.left :=
  (h.prop _).mpr D.cross.dense

lemma epi (h : D.Complement j) : Epi j where
  left_cancellation _ _ e := by
    have := h.dense
    exact QP.hom_ext (Sch.hom_ext_sd j.hom (congrArg QP.Hom.hom e))

end Complement

instance : IsOpenImmersion D.ι.hom.scheme.left := D.complement.isOpen

instance : IsAffineHom D.ι.hom.scheme.left := D.complement.affine

instance : Mono D.ι := D.complement.mono'

instance : Epi D.ι := D.complement.epi

/-- Maps interior into interior. -/
def MapsTo (f : X ⟶ Y) : Prop := D.openSub ≤ E.openSub.pull f.hom

namespace MapsTo

variable {D E} {f : X ⟶ Y}

lemma iff : D.MapsTo E f ↔
    ∀ {S} [CommRing S] {a : R →+* S} (x : X.space.pt a), D.Good x → E.Good (f.hom.app a x) :=
  ⟨fun h => fun x => Sch.OpenSub.contains_mono h (x := x), fun h => Sch.OpenSub.le_of_field (h _)⟩

lemma good (h : D.MapsTo E f) {x : X.space.pt a} (hx : D.Good x) :
    E.Good (f.hom.app a x) := iff.mp h _ hx


lemma of_field (h : ∀ {k} [Field k] {e : R →+* k} (x : X.space.pt e),
    D.Good x → E.Good (f.hom.app e x)) : D.MapsTo E f := Sch.OpenSub.le_of_field (h _)

lemma id (D : Boundary X) : D.MapsTo D (𝟙 X) := iff.mpr fun _ h => h

lemma comp {F : Boundary Z} {g : Y ⟶ Z} (h : D.MapsTo E f) (k : E.MapsTo F g) :
    D.MapsTo F (f ≫ g) := iff.mpr fun _ hx => k.good (h.good hx)

lemma bc (h : D.MapsTo E f) (a : R →+* S) : (D.bc a).MapsTo (E.bc a) (f.bc a) :=
  iff.mpr fun {_} _ {b} x => h.good (a := b.comp a) (x := x)

@[instance_reducible]
def away (h : D.MapsTo E f) : D.away ⟶ E.away :=
  ⟨E.openSub.lift (D.ι.hom ≫ f.hom) fun x => h.good x.property⟩

lemma away_ι (h : D.MapsTo E f) : h.away ≫ E.ι = D.ι ≫ f := rfl

lemma of_comp {i : W ⟶ X} {j : Z ⟶ Y} (hi : D.Complement i) (hj : E.Complement j)
    (g : W ⟶ Z) (w : i ≫ f = g ≫ j) : D.MapsTo E f := by
  refine iff.mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := (hi.range _).mpr hx
  exact (hj.range _).mp ⟨_, congr($(w.symm).hom.app _ y)⟩

end MapsTo


@[instance_reducible]
def none (X : QP R) : Boundary X where
  I := Empty
  cut := Cut.none _
  cross := Cross.empty _

lemma good_none (x : X.space.pt a) : (none X).Good x := fun i => Empty.elim i

lemma complement_none (X : QP R) : (none X).Complement (𝟙 X) where
  mono := by rw [QP.id_hom]; infer_instance
  range x := ⟨fun _ => good_none x, fun _ => ⟨_,rfl⟩⟩

@[instance_reducible]
def single (c : Cut X.space) (h : c.Regular) : Boundary X where
  I := Unit
  cut := c.single
  cross := Cut.single_cross.mpr h

@[simp]
lemma single_good (c : Cut X.space) (h : c.Regular) (x : X.space.pt a) :
    (single c h).Good x ↔ c.Good x := ⟨fun g => g (), fun g _ => g⟩

variable {J : Type} [Finite J]

@[instance_reducible]
def select (f : J → D.I) (hf : Function.Injective f) : Boundary X where
  I := J
  cut j := D.cut (f j)
  cross := D.cross.select f hf

lemma mapsTo_select (f : J → D.I) (hf : Function.Injective f) :
    D.MapsTo (D.select f hf) (𝟙 X) := MapsTo.iff.mpr fun _ h j => h (f j)

@[instance_reducible]
def sub (s : Set D.I) : Boundary X := D.select (fun i : s => i) Subtype.val_injective


abbrev PullOK (u : Y ⟶ X) := Cross (fun i => (D.cut i).pull u.hom)

lemma smooth (u : Y ⟶ X) [Smooth u.hom.scheme.left] : D.PullOK u :=
  D.cross.pull u.hom

@[instance_reducible]
def pull (u : Y ⟶ X) (h : D.PullOK u) : Boundary Y where
  I := D.I
  cut i := (D.cut i).pull u.hom
  cross := h

lemma mapsTo_pull (u : Y ⟶ X) (h : D.PullOK u) : (D.pull u h).MapsTo D u :=
  MapsTo.iff.mpr fun _ h => h

lemma pull_pb (u : Y ⟶ X) (h : D.PullOK u) :
    QP.PB (D.mapsTo_pull u h).away (D.pull u h).ι D.ι u :=
  D.complement.pb (D.pull u h).complement rfl

variable (F : Boundary X)

abbrev Crosses := Cross (Cut.join D.cut F.cut)

@[instance_reducible]
def join (h : D.Crosses F) : Boundary X where
  I := D.I ⊕ F.I
  cut := Cut.join D.cut F.cut
  cross := h

@[simp]
lemma join_good (h : D.Crosses F) (x : X.space.pt a) :
    (D.join F h).Good x ↔ D.Good x ∧ F.Good x := by
  change (Cut.away (Cut.join _ _)).contains _ ↔ _
  rw [Cut.away_join, Sch.OpenSub.contains_inf]; rfl

@[instance_reducible]
def prod : Boundary (X.prod Y) :=
  (D.pull _ (D.smooth (QP.prodFst X Y))).join (E.pull _ (E.smooth (QP.prodSnd X Y)))
    (D.cross.prod E.cross)


@[simp]
lemma prod_good (x : (X.prod Y).space.pt a) :
    (D.prod E).Good x ↔ D.Good x.1 ∧ E.Good x.2 := join_good _ _ _ _

lemma prod_bc (a : R →+* S) : (D.prod E).bc a = (D.bc a).prod (E.bc a) := rfl

lemma Complement.prod {D : Boundary X} {E : Boundary Y} {i : W ⟶ X} {j : Z ⟶ Y} (h : D.Complement i)
    (g : E.Complement j) : (D.prod E).Complement (i.prod j) where
  mono := (Sch.mono_iff_app _).mpr fun _ _ _ e =>
    Prod.ext (h.injective (congrArg Prod.fst e)) (g.injective (congrArg Prod.snd e))
  range x := by
    rw [contains, prod_good, ← contains, ← contains, ← h.range, ← g.range]
    constructor
    · rintro ⟨⟨y,z⟩,rfl⟩; exact ⟨⟨y,rfl⟩,⟨z,rfl⟩⟩
    · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩; exact ⟨(y,z),Prod.ext hy hz⟩


end Boundary

namespace QP

@[instance_reducible]
def ofClosed (X : QP R) {A : Sch R} (u : A ⟶ X.space)
    [IsClosedImmersion u.scheme.left] (h : Smooth A.scheme.hom) : QP R where
  space := A
  smooth := h
  qc := by rw [← Over.w u.scheme]; infer_instance
  qp := X.qp.of_immersion u

section

variable (X) (c : Cut X.space) (h : c.Regular)

@[instance_reducible]
def zero (h : c.Regular) : QP R := X.ofClosed c.ι h.smooth

@[instance_reducible]
def zeroι : X.zero c h ⟶ X := ⟨c.ι⟩

instance : IsClosedImmersion (X.zeroι c h).hom.scheme.left :=
  inferInstanceAs (IsClosedImmersion c.ι.scheme.left)

instance : Mono (X.zeroι c h) := QP.mono _ (inferInstanceAs (Mono c.ι))

@[instance_reducible]
def basic : QP R := X.onOpen c.basic inferInstance

@[instance_reducible]
def basicι : X.basic c ⟶ X := ⟨c.basic.ι⟩

instance : IsOpenImmersion (X.basicι c).hom.scheme.left :=
  inferInstanceAs (IsOpenImmersion c.basic.ι.scheme.left)

lemma basic_complement (h : c.Regular) :
    (Boundary.single c h).Complement (X.basicι c) := by
  change Realizes (Cut.away c.single) _
  rw [Cut.away_single]
  exact realizes_incl _ _

end
end QP


namespace Boundary

variable (D : Boundary X)

@[instance_reducible]
def meet : QP R := X.ofClosed (Cut.meetι D.cut) D.cross.smooth

@[instance_reducible]
def meetι : D.meet ⟶ X := ⟨Cut.meetι D.cut⟩

instance : IsClosedImmersion D.meetι.hom.scheme.left :=
  inferInstanceAs (IsClosedImmersion (Cut.meetι D.cut).scheme.left)

instance : Mono D.meetι := QP.mono _ (inferInstanceAs (Mono (Cut.meetι D.cut)))

lemma cutBy : Cut.CutBy D.cut D.meetι.hom := Cut.cutBy_meet _

lemma proj (h : X.Proj) : D.meet.Proj := h.of_proper D.meetι

lemma dim {n : ℕ} (h : X.Dim n) : D.meet.Dim (n - Nat.card D.I) :=
  D.cross.dim n

@[instance_reducible]
def meetMap (u : Y ⟶ X) (h : D.PullOK u) : (D.pull u h).meet ⟶ D.meet :=
  ⟨Cut.meetPull D.cut u.hom⟩

lemma meet_pb (u : Y ⟶ X) (h : D.PullOK u) :
    QP.PB (D.pull u h).meetι (D.meetMap u h) u D.meetι := Cut.pb_meet D.cut u.hom

/-- Pull boundary F to the closed intersection of D. -/
@[instance_reducible]
def onMeet (F : Boundary X) (h : D.Crosses F) : Boundary D.meet :=
  F.pull D.meetι (h.restrict D.cutBy)

variable (s : Set D.I)

/-- Closed stratum. -/
abbrev stratum := (D.sub s).meet

abbrev stratumι : D.stratum s ⟶ X := (D.sub s).meetι


/-- Boundary on a closed stratum. -/
@[instance_reducible]
def onStratum : Boundary (D.stratum s) := (D.sub s).onMeet (D.sub sᶜ) (D.cross.split s)

lemma mapsTo_stratum : (D.onStratum s).MapsTo (D.sub sᶜ) (D.stratumι s) :=
  (D.sub sᶜ).mapsTo_pull _ ((D.cross.split s).restrict (D.sub s).cutBy)

lemma interior_pb : QP.PB (D.mapsTo_stratum s).away (D.onStratum s).ι
    (D.sub sᶜ).ι (D.stratumι s) :=
  (D.sub sᶜ).pull_pb _ ((D.cross.split s).restrict (D.sub s).cutBy)

@[instance_reducible]
def stratumIncl {s t : Set D.I} (h : s ⊆ t) : D.stratum t ⟶ D.stratum s :=
  ⟨Cut.meetSelect (D.sub t).cut (Set.inclusion h)⟩

lemma stratum_pb (t : Set D.I) :
    QP.PB (D.stratumIncl (Set.subset_union_left (s := s) (t := t)))
      (D.stratumIncl Set.subset_union_right) (D.stratumι s) (D.stratumι t) :=
  Cut.pb_split (D.sub (s ∪ t)).cut (Set.inclusion Set.subset_union_left)
    (Set.inclusion Set.subset_union_right) (fun i =>
      i.property.imp (fun h => ⟨⟨_,h⟩,rfl⟩) (fun h => ⟨⟨_,h⟩,rfl⟩))

end Boundary

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
