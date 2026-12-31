module

public import OAI.CategoryTheory.Langlands.FreeAc.FreeNat

/-!
# A free additive cocone with directed joining arrows

Given additive functors `F : C → B` and `G : C → D`, the collage
`cat F G` freely combines B and D with a transformation joining the
images of C. Equivalently this is the lax pushout. We use this shape
in the joining theory (Paper 4). Here we work just with
the additive shapes; later we can extend action data to this shape.
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.Collage

open scoped Ac
open FreeAc

universe u v

variable {B C D : Ac.{u}} (F : AF C B) (G : AF C D)

abbrev vertices (B D : Ac) := B ⊕ D

inductive Generator : Signature (vertices B D) where
  | left {X Y : B} : Mor X Y → Generator (.leaf (.inl X)) (.leaf (.inl Y))
  | right {X Y : D} : Mor X Y → Generator (.leaf (.inr X)) (.leaf (.inr Y))
  | join (X : C) : Generator (.leaf (.inl (F X))) (.leaf (.inr (G X)))

inductive Equ : Equations (Generator F G) where
  | left_id (X : B) :
      Equ _ _ (.gen (.left (aid X))) (.id _)
  | left_seq {X Y Z : B} (f : Mor X Y) (g : Mor Y Z) :
      Equ _ _ (.gen (.left (f ≫ₐ g))) (.gen (.left f) ≫ₜₐ .gen (.left g))
  | left_add {X Y : B} (f g : Mor X Y) :
      Equ _ _ (.gen (.left (f+g))) (.add (.gen (.left f)) (.gen (.left g)))
  | right_id (X : D) :
      Equ _ _ (.gen (.right (aid X))) (.id _)
  | right_seq {X Y Z : D} (f : Mor X Y) (g : Mor Y Z) :
      Equ _ _ (.gen (.right (f ≫ₐ g))) (.gen (.right f) ≫ₜₐ .gen (.right g))
  | right_add {X Y : D} (f g : Mor X Y) :
      Equ _ _ (.gen (.right (f+g))) (.add (.gen (.right f)) (.gen (.right g)))
  | natural {X Y : C} (f : Mor X Y) :
      Equ _ _ (.gen (.left (F.map f)) ≫ₜₐ .gen (.join Y))
        (.gen (.join X) ≫ₜₐ .gen (.right (G.map f)))

abbrev cat : Ac := FreeAc.cat (Equ F G)

@[instance_reducible]
def left : AF B (cat F G) where
  obj X := leaf _ (.inl X)
  map f := gen _ (.left f)
  map_aid X := realize_eq _ (.left_id X)
  map_add f g := realize_eq _ (.left_add f g)
  map_seq f g := realize_eq _ (.left_seq f g)

@[instance_reducible]
def right : AF D (cat F G) where
  obj X := leaf _ (.inr X)
  map f := gen _ (.right f)
  map_aid X := realize_eq _ (.right_id X)
  map_add f g := realize_eq _ (.right_add f g)
  map_seq f g := realize_eq _ (.right_seq f g)

def join : AT (F.seq (left F G)) (G.seq (right F G)) where
  app X := gen _ (.join X)
  natural f := realize_eq _ (.natural f)

def edge (X : C) : Mor (left F G (F X)) (right F G (G X)) := (join F G).app X

theorem edge_natural {X Y : C} (f : Mor X Y) :
    (left F G).map (F.map f) ≫ₐ edge F G Y =
      edge F G X ≫ₐ (right F G).map (G.map f) :=
  (join F G).natural f

variable {F G} {K : Ac.{v}} (P : AF B K) (Q : AF D K) (t : AT (F.seq P) (G.seq Q))

def assignment : Rep (Generator F G) K where
  obj := Sum.elim P Q
  map := Generator.rec
    (motive := fun X Y _ => Mor (X.eval <| Sum.elim P Q) (Y.eval <| Sum.elim P Q))
    P.map Q.map t.app

theorem valid : (assignment P Q t).Valid (Equ F G) := by
  intro _ _ _ _ h
  cases h with
  | left_id X => exact P.map_aid X
  | right_id X => exact Q.map_aid X
  | left_seq f g => exact P.map_seq f g
  | right_seq f g => exact Q.map_seq f g
  | left_add f g => exact P.map_add f g
  | right_add f g => exact Q.map_add f g
  | natural f => exact t.natural f

def lift : AF (cat F G) K :=
  (assignment P Q t).lift (valid P Q t)

theorem left_lift : (left F G).seq (lift P Q t) = P := rfl
theorem right_lift : (right F G).seq (lift P Q t) = Q := rfl

theorem lift_edge (X : C) :
    (lift P Q t).map (edge F G X) = t.app X := rfl

end OAI.NumberTheory.Langlands.Collage

namespace OAI.NumberTheory.Langlands.Collage

open scoped Ac

universe u v

variable {B C D : Ac.{u}} {F : AF C B} {G : AF C D} {K : Ac.{v}}
  {H H' : AF (cat F G) K}

theorem at_ext {a b : AT H H'}
    (l : ∀ X : B, a.app (left F G X) = b.app (left F G X))
    (r : ∀ X : D, a.app (right F G X) = b.app (right F G X)) :
    a = b :=
  FreeAc.at_ext (Sum.rec l r)

variable (H H')
  (l : AT ((left F G).seq H) ((left F G).seq H'))
  (r : AT ((right F G).seq H) ((right F G).seq H'))

def Commute : Prop :=
  ∀ X, H.map (edge F G X) ≫ₐ r.app (G X) = l.app (F X) ≫ₐ H'.map (edge F G X)

def glue (c : Commute H H' l r) : AT H H' :=
  FreeAc.extend H H' (Sum.rec l.app r.app) (by
    intro _ _ g
    cases g with
    | left f => exact l.natural f
    | right f => exact r.natural f
    | join X => exact c X)

theorem glue_left (c : Commute H H' l r) (X) :
    (glue H H' l r c).app (left F G X) = l.app X := rfl

theorem glue_right (c : Commute H H' l r) (X) :
    (glue H H' l r c).app (right F G X) = r.app X := rfl

variable
  (L : AI ((left F G).seq H) ((left F G).seq H'))
  (R : AI ((right F G).seq H) ((right F G).seq H'))
  (c : Commute H H' L.hom R.hom)

def glueIso (c : Commute H H' L.hom R.hom) : AI H H' :=
  (glue H H' _ _ c).iso (FreeAc.isIso_induction _ (by
    rintro (x|x)
    · exact (L.app x).hom_isIso
    · exact (R.app x).hom_isIso))

theorem glueIso_left (X) : (glueIso H H' L R c).app (left F G X) = L.app X :=
  IsoA.ext rfl

theorem glueIso_right (X) : (glueIso H H' L R c).app (right F G X) = R.app X :=
  IsoA.ext rfl



private def addZero (X Y : K) (h : IsZeroA Y) : IsoA X (bip X Y) where
  hom := bip.inl
  inv := bip.fst
  hom_inv := bip.inl_fst _ _
  inv_hom := by simpa only [h.eq_from bip.inr, Mor.seq_zero, add_zero] using bip.total X Y

private def exchange (X Y Z W : K) :
    IsoA (bip (bip X Y) (bip Z W)) (bip (bip X Z) (bip Y W)) :=
  let mid :=
    ((bip.assoc Y Z W).symm.trans
      (bip.iso (bip.swap Y Z) (.refl _))).trans (bip.assoc Z Y W)
  ((bip.assoc ..).trans (bip.iso (.refl _) mid)).trans (bip.assoc ..).symm

theorem span (Z : cat F G) :
    ∃ X Y, Nonempty (IsoA Z (bip (left F G X) (right F G Y))) := by
  have hl := (left F G).map_isZero (IsZeroA.zero _)
  have hr := (right F G).map_isZero (IsZeroA.zero _)
  induction Z using FreeAc.obj_induction with
  | zero =>
    exact ⟨0, 0, ⟨(left F G).zeroIso.symm.trans (addZero _ _ hr)⟩⟩
  | leaf v =>
    rcases v with x|y
    · exact ⟨x, 0, ⟨addZero _ _ hr⟩⟩
    · exact ⟨0, y, ⟨(addZero _ _ hl).trans (bip.swap ..)⟩⟩
  | pair _ _ a b =>
    obtain ⟨x,y,⟨i⟩⟩ := a
    obtain ⟨x',y',⟨j⟩⟩ := b
    exact ⟨bip x x', bip y y', ⟨((bip.iso i j).trans (exchange ..)).trans
      (bip.iso ((left F G).bipIso x x').symm ((right F G).bipIso y y').symm)⟩⟩

end OAI.NumberTheory.Langlands.Collage

