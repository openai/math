module

public import Mathlib.CategoryTheory.Preadditive.Basic

/-! # Local crossings and splittings -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open CategoryTheory

variable {C D : Type} [Category.{0} C] [Category.{0} D]

/-- Local crossing: move a second operation U past an incoming arrow. -/
structure Adder (S T : C ⥤ C) (β : S ⟶ T) (U : C ⥤ C) (X : C) where
  left : U.obj (S.obj X) ≅ S.obj (U.obj X)
  right : U.obj (T.obj X) ≅ T.obj (U.obj X)
  square : U.map (β.app X) ≫ right.hom = left.hom ≫ β.app (U.obj X)

/-- Naturality over f. -/
def Adder.Motion {S T : C ⥤ C} {β : S ⟶ T} {U : C ⥤ C} {X Y : C}
    (f : X ⟶ Y) (x : Adder S T β U X) (y : Adder S T β U Y) : Prop :=
  U.map (S.map f) ≫ y.left.hom = x.left.hom ≫ S.map (U.map f) ∧
  U.map (T.map f) ≫ y.right.hom = x.right.hom ≫ T.map (U.map f)

/-- Natural retraction through n copies. -/
structure Split [Preadditive D] (n : ℕ) (F G : C ⥤ D) where
  up : Fin n → (F ⟶ G)
  down : Fin n → (G ⟶ F)
  total (X) : ∑ i, (up i).app X ≫ (down i).app X = 𝟙 _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
