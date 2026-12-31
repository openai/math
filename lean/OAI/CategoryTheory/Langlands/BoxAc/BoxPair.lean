module

public import OAI.CategoryTheory.Langlands.TensorBifunctor
public import OAI.CategoryTheory.Langlands.BoxAc.AbelBox
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Pairing additive functors on a box product

Central action formulas: when the first (second) functor is tensor,
the right action in the first (second) variable maps to the corresponding
right action in the target.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.BoxAc

open NumberTheory.Langlands

open scoped Ac

universe u

variable {A B : Ac.{u}} {C : Ac} [Tensor C]

@[instance_reducible]
def pairing (F : AF A C) (G : AF B C) : AF (cat A B) C :=
  lift ((tensorBi C).pre F G)

theorem pairing_box (F : AF A C) (G : AF B C) (X Y) :
    pairing F G (box A B X Y) = F X ⊗ₒ G Y := rfl

theorem pairing_map_box (F : AF A C) (G : AF B C)
    {X X' : A} {Y Y' : B} (f : Mor X X') (g : Mor Y Y') :
    (pairing F G).map ((box A B).map f g) = F.map f ⊗ₐ G.map g := rfl

section Left

variable [Tensor A] (F : TFun A C) (G : AF B C)

@[instance_reducible]
def actLeft (B : Ac.{u}) (x : A) : AF (cat A B) (cat A B) :=
  lift ((box A B).pre (tRight x) (AF.id B))

def slideLeft (x X : A) (Z : C) :
    IsoA ((F X ⊗ₒ Z) ⊗ₒ F x) (F (X ⊗ₒ x) ⊗ₒ Z) :=
  (tAssoc ..).trans <|
    (IsoA.tensor (.refl _) (tBraid ..)).trans <|
    (tAssoc ..).symm.trans <| (F.mul ..).tensor (.refl _)

theorem slideLeft_nat {x X x' X' : A} {Z Z' : C}
    (r : Mor x x') (f : Mor X X') (h : Mor Z Z') :
    (F.map f ⊗ₐ h) ⊗ₐ F.map r ≫ₐ (slideLeft F x' X' Z').hom =
    (slideLeft F x X Z).hom ≫ₐ F.map (f ⊗ₐ r) ⊗ₐ h := by
  unfold slideLeft
  strings [F]

def slidePairLeft (x : A) :
    AI ((pairing F G).seq (tRight (F x)))
      ((actLeft B x).seq (pairing F G)) :=
  extendIso {
    app X Y := slideLeft F x X (G Y)
    natural f g := by
      have h := slideLeft_nat F (aid x) f (G.map g)
      rw [F.map_aid] at h
      exact h
  }

theorem slidePairLeft_box (x X : A) (Y : B) :
    (slidePairLeft F G x).app (box A B X Y) = slideLeft F x X (G Y) :=
  IsoA.ext rfl

end Left

section Right

variable [Tensor B] (F : AF A C) (G : TFun B C)

@[instance_reducible]
def actRight (A : Ac.{u}) (y : B) : AF (cat A B) (cat A B) :=
  lift ((box A B).pre (AF.id A) (tRight y))

def slideRight (y : B) (Z : C) (Y : B) :
    IsoA ((Z ⊗ₒ G Y) ⊗ₒ G y) (Z ⊗ₒ G (Y ⊗ₒ y)) :=
  (tAssoc ..).trans (IsoA.tensor (.refl _) (G.mul ..))

theorem slideRight_nat {y y' : B} {Z Z' : C} {Y Y' : B}
    (r : Mor y y') (f : Mor Z Z') (g : Mor Y Y') :
    (f ⊗ₐ G.map g) ⊗ₐ G.map r ≫ₐ (slideRight G y' Z' Y').hom =
    (slideRight G y Z Y).hom ≫ₐ f ⊗ₐ G.map (g ⊗ₐ r) := by
  unfold slideRight
  strings [G]

def slidePairRight (y : B) :
    AI ((pairing F G).seq (tRight (G y)))
      ((actRight A y).seq (pairing F G)) :=
  extendIso {
    app X Y := slideRight G y (F X) Y
    natural f g := by
      have h := slideRight_nat G (aid y) (F.map f) g
      rw [G.map_aid] at h
      exact h
  }

theorem slidePairRight_box (y : B) (X : A) (Y : B) :
    (slidePairRight F G y).app (box A B X Y) = slideRight G y (F X) Y :=
  IsoA.ext rfl

end Right

end OAI.CategoryTheory.Langlands.BoxAc
