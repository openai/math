module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Carrier
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film

/-!
# Compatibility data between a coat reader and a specialization

On K-assets. Viewing a Film at the actor's wire, wash is the specialization
of cuts, after changing coordinates. Passive K-arrows are visible, with the
obvious image.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

structure Canvas (K : Ac.{0}) [Tensor K] where
  H : Heart
  see : AF K H.C
  port : Porthole see

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
open Coat Supply

abbrev Canvas.sys (c : Canvas K) := c.port.sys

/-! Basic compatibility. -/

variable (x : Costume E S)

abbrev ink := Coat.Medium x.B.A

abbrev admits (d : ink x) {X Y : x.B.N} (f : Mor X Y) : Prop :=
  d.ok (x.B.F.map f)

abbrev lit (d : ink x) {X Y : x.B.N} (e : IsoA X Y) : Prop :=
  admits x d e.hom ∧ admits x d e.inv

structure Still (d : ink x) : Prop where
  map {X Y} (f : Mor X Y) : admits x d (x.wire.map f)
  join (X Y) : lit x d (x.wire.mul X Y)
  one : lit x d x.wire.unit

variable {x}

abbrev letter (x : Costume E S) := x.wire.toAF.seq x.B.F

/-- Picture data over the specified canvas and specialization. -/
structure Image (v : x.View) (d : ink x) (c : Canvas K) where
  σ : (tags x v).Spec c.sys
  film : Film (x.eye v) d c.H
  seat (X : K) : IsoA (c.see X) (film.v (x.wire X))
  wash {X : K} (p : (tags x v).pred X) :
    film.wash (x.wire X) p = (seat X).hom.push (σ.sp p)
  passive {X Y : K} (f : Mor X Y) :
    c.see.map f ≫ₐ (seat Y).hom = (seat X).hom ≫ₐ film.sp ((letter x).map f)

variable {v : x.View} {d : ink x} {c : Canvas K} {X Y : K}

abbrev Image.print (i : Image v d c) (m : x.Msg X Y) : Mor (c.see X) (c.see Y) :=
  (i.seat X).hom ≫ₐ i.film.sp m ≫ₐ (i.seat Y).inv

abbrev live (x : Costume E S) (v : x.View) : Canvas K where
  H := (x.socket v).H
  see := x.wire.toAF.seq (x.eye v).eval
  port := tagPort x v

abbrev mirror (x : Costume E S) (v : x.View) (d : ink x) :
    Image v d (live x v) where
  σ := .id _
  film := {
    v := (x.eye v).eval
    wash := fun _ => RankMono.id _
    sp := (x.eye v).map
    follows := fun _ _ => le_rfl
    add := fun _ _ => (x.eye v).view.map_add ..
    seq := fun _ _ => (x.eye v).view.map_seq ..
    id := fun _ => (x.eye v).view.map_aid _ }
  seat _ := .refl _
  wash := fun _ => (Mor.aid_push _).symm
  passive := fun _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm

/-! PG graph in the image. For EP (embedding), specializing the range
readily gives range. For D washes use this graph format:
specialize the range of (id, pair), *then* project to its second
coordinate to read the range. -/

variable {Z : K}

abbrev duo (x : Costume E S) (f : x.Msg X Y) (g : x.Msg X Z) : x.Msg X (bip Y Z) :=
  x.pair f g

abbrev fork (c : Canvas K) (f : Mor (c.see X) (c.see Y)) (g : Mor (c.see X) (c.see Z)) :
    Mor (c.see X) (c.see (bip Y Z)) :=
  f ≫ₐ c.see.map bip.inl + g ≫ₐ c.see.map bip.inr

abbrev icon (c : Canvas K) (f : Mor (c.see X) (c.see Y)) (g : Mor (c.see X) (c.see Z)) :
    c.sys.pred (bip Y Z) :=
  (fork c f g).range

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
