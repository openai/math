module

public import Mathlib.CategoryTheory.Iso

/-!
# Weak universal property of a lax pullback

Same properties as IsComma (which is for strict dg functors); here
for ordinary functors.
-/

public section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {C : Type*} {D : Type*} {E : Type*} {T : Type*}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} T]
    (F : C ⥤ E) (G : D ⥤ E)
    (p : T ⥤ C) (q : T ⥤ D)
    (arr : ∀ X, F.obj (p.obj X) ⟶ G.obj (q.obj X))

structure IsLax : Prop where
  natural {X Y} (f : X ⟶ Y) :
    arr X ≫ G.map (q.map f) = F.map (p.map f) ≫ arr Y
  essSurj {x y} (e : F.obj x ⟶ G.obj y) :
    ∃ (X : T) (i : p.obj X ≅ x) (j : q.obj X ≅ y),
      arr X ≫ G.map j.hom = F.map i.hom ≫ e
  full {X Y} (a : p.obj X ⟶ p.obj Y) (b : q.obj X ⟶ q.obj Y)
    (comm : arr X ≫ G.map b = F.map a ≫ arr Y) :
    ∃ f : X ⟶ Y, p.map f = a ∧ q.map f = b
  iso {X Y} (f : X ⟶ Y) : IsIso (p.map f) → IsIso (q.map f) → IsIso f

end OAI.NumberTheory.Langlands.DG
