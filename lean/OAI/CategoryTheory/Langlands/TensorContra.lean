module

public import OAI.CategoryTheory.Langlands.AbelContra
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! # Monoidal structure on contravariant functors -/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac} [Tensor C] [Tensor D]

/-- Symmetric monoidal structure on a contravariant functor. -/
structure Contra.Monoidal (F : Contra C D) where
  mul : ∀ X Y, IsoA (F X ⊗ₒ F Y) (F (X ⊗ₒ Y))
  unit : IsoA (tUnit D) (F (tUnit C))
  mul_nat : ∀ {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    F.map f ⊗ₐ F.map g ≫ₐ (mul _ _).hom = (mul _ _).hom ≫ₐ F.map (f ⊗ₐ g)
  assoc : ∀ X Y Z,
    (mul X Y).hom ▷ₐ F Z ≫ₐ (mul _ _).hom ≫ₐ F.map (tAssoc X Y Z).inv =
    (tAssoc (F X) (F Y) (F Z)).hom ≫ₐ F X ◁ₐ (mul Y Z).hom ≫ₐ (mul _ _).hom
  braid : ∀ X Y,
    (mul X Y).hom ≫ₐ F.map (tBraid X Y).inv = (tBraid _ _).hom ≫ₐ (mul Y X).hom
  lunit : ∀ X,
    unit.hom ▷ₐ F X ≫ₐ (mul _ _).hom ≫ₐ F.map (tLUnit X).inv = (tLUnit (F X)).hom
  runit : ∀ X,
    F X ◁ₐ unit.hom ≫ₐ (mul _ _).hom ≫ₐ F.map (tRUnit X).inv = (tRUnit (F X)).hom

/-- Compatibility of the unit with monoidal structures. -/
structure AntiUnit.Respects {F : Contra C D} {G : Contra D C} (u : AntiUnit F G)
    (s : F.Monoidal) (t : G.Monoidal) : Prop where
  unit : t.unit.hom ≫ₐ G.map s.unit.inv = (u.app (tUnit C)).hom
  mul : ∀ X Y,
    (u.app X).hom ⊗ₐ (u.app Y).hom ≫ₐ (t.mul _ _).hom ≫ₐ G.map (s.mul X Y).inv =
      (u.app (X ⊗ₒ Y)).hom

end OAI.CategoryTheory.Langlands
