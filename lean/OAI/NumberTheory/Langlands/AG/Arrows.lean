module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic

/-!
# Additional arrows between points

For weak-perfect K-theory with equivariance we allow arrows in addition to the
obvious arrows between points of a space, e.g. actions. We need remarkably little
structure here: a comp operation suffices.
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k]

/-- System of arrows between points. -/
structure Arrows (X : Space k) where
  arr {A B} (φ : A ⟶ B) (x : X A) (y : X B) : Type
  comp {A B C} {φ : A ⟶ B} {ψ : B ⟶ C} {x y z} :
    arr φ x y → arr ψ y z → arr (φ ≫ ψ) x z

namespace Arrows

/-- Ordinary point functoriality. -/
def plain (X : Space k) : Arrows X where
  arr φ x y := PLift (X.map φ x = y)
  comp a b := ⟨by rw [X.map_comp,a.down,b.down]⟩

variable {X Y Z : Space k}

/-- Compatibility of a space morphism. -/
structure Map (f : X ⟶ Y) (F : Arrows X) (G : Arrows Y) where
  arr {A B} {φ : A ⟶ B} {x : X A} {y : X B} :
    F.arr φ x y → G.arr φ (f.app x) (f.app y)
  arr_comp {A B C} {φ : A ⟶ B} {ψ : B ⟶ C} {x y z} (a : F.arr φ x y) (b : F.arr ψ y z) :
    arr (F.comp a b) = G.comp (arr a) (arr b)

/-- Identity -/
def id (F : Arrows X) : Map (𝟙 X) F F where
  arr a := a
  arr_comp _ _ := rfl

variable {F : Arrows X} {G : Arrows Y} {H : Arrows Z} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Composition -/
def Map.trans (u : Map f F G) (v : Map g G H) : Map (f ≫ g) F H where
  arr a := v.arr (u.arr a)
  arr_comp a b := congrArg v.arr (u.arr_comp a b) |>.trans (v.arr_comp _ _)

/-- Ordinary point functoriality. -/
def plainMap (f : X ⟶ Y) : Map f (plain X) (plain Y) where
  arr a := ⟨by rw [← f.naturality,a.down]⟩
  arr_comp _ _ := rfl

end Arrows
end OAI.NumberTheory.Langlands.AG
