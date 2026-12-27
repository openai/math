module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary

/-!
# Cuts and boundaries along point families
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {k : Type} [CommRing k]

section

variable {X Y : Sch R} {B : Sch k} {p : B.PointMap R}
variable {s : k →+* S} {t : k →+* T}

namespace Common

namespace Sch

variable {x : (X.along p).pt s} {y : (X.along p).pt t}
variable {i : S →+* T} {h : i.comp s = t}

lemma along_nat (e : (X.along p).map i h x = y) :
    i.comp (p.app s x.1) = p.app t y.1 := by
  subst y; exact p.naturality i h x.1

lemma along_triangle (e : (X.along p).map i h x = y) :
    X.map i (along_nat e) x.2 = y.2 := by
  subst y; rfl

end Sch

namespace LineBundle

open Sch

@[instance_reducible]
def along (L : LineBundle X) (p : B.PointMap R) : LineBundle (X.along p) where
  fiber x := L.fiber x.2
  map i _ e := L.map i _ (along_triangle e)
  map_id x := L.map_id x.2
  map_map i _ e j _ e' := L.map_map i _ (along_triangle e) j _ (along_triangle e')

variable {L M : LineBundle X}

@[instance_reducible]
def Section.along (f : L.Section) (p : B.PointMap R) : (L.along p).Section where
  app x := f.app x.2
  naturality i _ e := f.naturality i _ (along_triangle e)

@[instance_reducible]
def Iso.along (g : L.Iso M) (p : B.PointMap R) : (L.along p).Iso (M.along p) where
  app x := g.app x.2
  naturality i _ e := g.naturality i _ (along_triangle e)


lemma Generated.along {I : Type*} {f : I → L.Section}
    (h : Generated f) (p : B.PointMap R) : Generated (fun i => (f i).along p) :=
  fun x => h x.2

abbrev restrict (L : LineBundle X) (a : k →+* R) : LineBundle (X.restrict a) :=
  L.along (.spec a)

abbrev Section.restrict (f : L.Section) (a : k →+* R) : (L.restrict a).Section :=
  f.along (.spec a)

abbrev Iso.restrict (g : L.Iso M) (a : k →+* R) : (L.restrict a).Iso (M.restrict a) :=
  g.along (.spec a)

lemma transport_symm {a a' : R →+* S} {x : X.pt a} {y : X.pt a'}
    {h : a = a'} (e : X.map (.id S) h x = y) : X.map (.id S) h.symm y = x := by
  subst a' y; simp

variable (L)

/-- Transport as a fiber equivalence. Strict base change. -/
@[instance_reducible]
def transportFiber {a a' : R →+* S} {x : X.pt a} {y : X.pt a'}
    (h : a = a') (e : X.map (.id S) h x = y) :
    L.fiber x ≃ₗ[S] L.fiber y where
  toFun := L.map _ _ e
  invFun := L.map _ _ (transport_symm e)
  map_add' := map_add _
  map_smul' := (L.map _ _ e).map_smul
  left_inv _ := (L.map_map _ _ _ _ _ _ _).trans (L.map_id ..)
  right_inv _ := (L.map_map _ _ _ _ _ _ _).trans (L.map_id ..)


/-- Compare BC with the restriction of an along to a fiber. -/
@[instance_reducible]
def fiberAlongIso (p : B.PointMap R) (b : B.pt (.id k)) :
    (L.bc (p.app _ b)).Iso ((L.along p).pull (X.fiberAlong p b)) where
  app {_} _ {s} _ := L.transportFiber (p.naturality s rfl b) rfl
  naturality {_ _} _ _ {s t} {_ _} i h e z :=
    (L.map_map (.id _) (p.naturality s rfl b) rfl i _
      (along_triangle (point_naturality (X.fiberAlong p b) e)) z).trans
        (L.map_map i (right_whisker _ h) e (.id _) (p.naturality t rfl b) rfl z).symm

def restrictSections (a : k →+* R) :
    L.Section ≃+ (L.restrict a).Section where
  toFun f := f.restrict a
  invFun g := (g.bc a).pull (X.restrictIncl a)
  left_inv _ := rfl
  right_inv _ := by
    ext _ _ s z
    obtain ⟨⟨_,rfl⟩,_⟩ := z
    rfl
  map_add' _ _ := rfl

end LineBundle
end Common

namespace Plate

variable {c d : Cut X} {I : Type} {C : I → Cut X}
open Cut Sch

@[instance_reducible]
def Cut.along (c : Cut X) (p : B.PointMap R) : Cut (X.along p) :=
  ⟨c.L.along p, c.s.along p⟩

@[instance_reducible]
def Cut.Iso.along (g : c.Iso d) (p : B.PointMap R) :
    (c.along p).Iso (d.along p) :=
  ⟨g.e.along p, LineBundle.Section.ext fun x => g.app x.2⟩


abbrev Cut.restrict (c : Cut X) (a : k →+* R) := c.along (.spec a)

@[instance_reducible]
def Cut.fiberAlongIso (c : Cut X) (p : B.PointMap R) (b : B.pt (.id k)) :
    (c.bc (p.app _ b)).Iso ((c.along p).pull (X.fiberAlong p b)) :=
  ⟨c.L.fiberAlongIso p b, LineBundle.Section.ext fun {_} _ {s} x =>
    c.s.naturality (x := x) (.id _) (p.naturality s rfl b) rfl⟩

lemma CrossAt.along (z : (X.along p).pt s) (h : CrossAt C z.2) :
    CrossAt (fun i => (C i).along p) z := by
  let f := X.fiberAlong (p.bc s) z.1
  have h' : CrossAt (fun i => ((C i).along (p.bc s)).pull f) (a := .id S) z.2 :=
    CrossAt.iso (C := fun i => (C i).bc (p.app s z.1)) (a := .id S) (x := z.2) h
      (fun i => (C i).fiberAlongIso (p.bc s) z.1)
  have := CrossAt.of_pull f (C := fun i => (C i).along (p.bc s)) h'
  rw [show f.app (.id S) z.2 = z from X.fiberAlong_app (p.bc s) z.1 z.2] at this
  exact this

lemma Cross.along (h : Cross C) (p : B.PointMap R) : Cross (fun i => (C i).along p) :=
  ⟨fun z => .along z (h.atPt _)⟩

lemma Cut.Regular.along (h : c.Regular) (p : B.PointMap R) : (c.along p).Regular :=
  single_cross.mp ((single_cross.mpr h).along p)


lemma Cross.along_join [Smooth X.scheme.hom] {J : Type} {D : J → Cut B}
    (h : Cross C) (g : Cross D) (p : B.PointMap R) :
    Cross (join (fun i => (C i).along p) (fun j => (D j).pull (X.projAlong p))) := by
  have : Smooth _ := X.prop_projAlong @Smooth inferInstance p
  constructor
  intro S _ s z
  let f := X.fiberAlong (p.bc s) z.1
  let A (j) := ((D j).bc s).pull (X.projAlong (p.bc s))
  change CrossAt (join (fun i => (C i).along (p.bc s)) A) (a := .id S) z
  have eqz : f.app (.id S) z.2 = z := X.fiberAlong_app (p.bc s) z.1 z.2
  rw [← eqz]
  apply CrossAt.swap
  apply CrossAt.join_of_pull
  · intro j hj v
    rw [eqz] at hj
    change (D j).Zero z.1 at hj
    exact hj.map _ rfl
  · rw [eqz]
    exact (g.pull (X.projAlong p)).atPt z
  · exact ((h.bc (p.app s z.1)).iso (fun i => (C i).fiberAlongIso (p.bc s) z.1)).atPt
      (e := .id S) z.2


lemma GeoOps.along_mono {u : Y ⟶ X} (h : Mono u) (p : B.PointMap R) :
    Mono (u.along p) := by
  refine (mono_iff_app _).mpr ?_
  rintro _ _ _ ⟨b,y⟩ ⟨b',y'⟩ e
  obtain rfl : b = b' := congrArg Sigma.fst e
  obtain rfl : y = y' := (mono_iff_app _).mp h _ (Sigma.mk.inj_iff.mp e).2.eq
  rfl

lemma GeoOps.range_along (u : Y ⟶ X) (z : (X.along p).pt s) :
    z ∈ Set.range ((u.along p).app s) ↔ z.2 ∈ Set.range (u.app (p.app _ z.1)) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.2,rfl⟩
  · rintro ⟨y,e⟩
    exact ⟨⟨z.1,y⟩,congrArg (Sigma.mk _) e⟩

lemma Cut.CutBy.along {u : Y ⟶ X} (h : CutBy C u) (p : B.PointMap R) :
    CutBy (fun i => (C i).along p) (u.along p) where
  mono := GeoOps.along_mono h.mono p
  range z := (GeoOps.range_along _ _).trans (h.range z.2)

end Plate

@[instance_reducible]
def Common.Sch.OpenSub.along (V : X.OpenSub) (p : B.PointMap R) : (X.along p).OpenSub where
  contains z := V.contains z.2
  definesOpen := ⟨X.backAlong p ⁻¹ᵁ V.opens, fun z => (V.contains_iff z.2).trans <| by
    rw [← X.probe_backAlong p z, Set.range_subset_iff, Set.range_subset_iff]
    rfl⟩

end


namespace Plate

variable {X Y : QP R} {B C : QP k}

lemma QP.Realizes.along {V : X.space.OpenSub} {u : Y ⟶ X} (h : Realizes V u)
    (p : B.space.PointMap R) :
    Realizes (X := X.along p) (V.along p) (u.along p) where
  mono := GeoOps.along_mono h.mono p
  range z := (GeoOps.range_along _ _).trans (h.range z.2)

namespace Boundary

variable (D : Boundary X) (p : B.space.PointMap R)

@[instance_reducible]
def along : Boundary (X.along p) where
  I := D.I
  cut i := (D.cut i).along p
  cross := D.cross.along p

abbrev restrict (a : k →+* R) (ha : a.Smooth) : Boundary (X.restrict a ha) :=
  D.along (QP.paramSpec a ha)

variable {D p} in
lemma Complement.along {j : Y ⟶ X} (h : D.Complement j) (p : B.space.PointMap R) :
    (D.along p).Complement (j.along p) :=
  QP.Realizes.along h p

variable {D p} in
lemma MapsTo.along {E : Boundary Y} {u : X ⟶ Y} (h : D.MapsTo E u)
    (p : B.space.PointMap R) :
    (D.along p).MapsTo (E.along p) (u.along p) :=
  iff.mpr fun z => h.good (x := z.2)


@[instance_reducible]
def awayAlong : D.away.along p ≅ (D.along p).away :=
  QP.isoMk
    { hom := ⟨fun _ z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩, fun _ _ _ => rfl⟩
      inv := ⟨fun _ z => ⟨z.1.1,z.1.2,z.2⟩, fun _ _ _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

@[instance_reducible]
def meetAlong : D.meet.along p ≅ (D.along p).meet :=
  QP.isoMk
    { hom := ⟨fun _ z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩, fun _ _ _ => rfl⟩
      inv := ⟨fun _ z => ⟨z.1.1,z.1.2,z.2⟩, fun _ _ _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

variable (E : Boundary B)

@[instance_reducible]
def combined : Boundary (X.along p) :=
  (D.along p).join (E.pull _ (E.smooth (X.projAlong p)))
    (D.cross.along_join E.cross p)

lemma combined_good {s : k →+* S} (z : (X.along p).space.pt s) :
    (D.combined p E).Good z ↔ D.Good z.2 ∧ E.Good z.1 :=
  join_good _ _ _ _


variable {D E p}

lemma Complement.combined {i : Y ⟶ X} {j : C ⟶ B}
    (hi : D.Complement i) (hj : E.Complement j) (p : B.space.PointMap R) :
    (D.combined p E).Complement (Y.pullAlong p j ≫ i.along p) where
  mono := by
    apply (Sch.mono_iff_app _).mpr
    rintro S _ s ⟨c,y⟩ ⟨c',y'⟩ h
    obtain rfl : c = c' := hj.injective (congrArg Sigma.fst h)
    obtain rfl : y = y' := hi.injective (Sigma.mk.inj_iff.mp h).2.eq
    rfl
  range z := by
    rw [contains, combined_good]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨hi.good w.2, hj.good w.1⟩
    · obtain ⟨b,x⟩ := z
      rintro ⟨hx,hb⟩
      obtain ⟨c,rfl⟩ := (hj.range b).mpr hb
      obtain ⟨y,rfl⟩ := (hi.range x).mpr hx
      exact ⟨⟨c,y⟩,rfl⟩

end Boundary

end Plate
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
