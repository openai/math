module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.MonoidalStructure

/-!
# Maps between arithmetics

Here `R S : Arith` (Paper 1).

* `Map R S` is an arithmetic extension sans strength: compatible exact tensor functors
  preserving degree, rank and bundles. (Places are not extra data here; canonical
  transport will be available separately.) Strongness defined separately.
* `TMap` is similar but need not preserve degree and rank.
* `AddMap` further forgets tensor compatibility.

They allow for coherent comparison **isomorphisms**, not just equalities.
All three provide `m.c`, `m.g` (additive functors), `m.fiber` (comparison),
`m.bundle` (image of a bundle); the first two also provide `m.cT` and `m.gT`
as tensor functors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

/-- Pair of exact additive functors on coherent and generic categories,
compatible with generic fiber, and preserving bundles. -/
structure AddMap (R S : Arith) where
  c : AF R.C S.C
  g : AF R.G S.G
  fiber : AI (c.seq S.η) (R.η.seq g)
  exactC : c.Exact
  exactG : g.Exact
  isBundle : ∀ {X : R.C} [IsBundle X], IsBundle (c X)

/-- Compatible tensor functors, no conditions on rank and degree. -/
structure TMap (R S : Arith) extends AddMap R S where
  tc : c.Monoidal
  tg : g.Monoidal
  fiber_mul : ∀ X Y : R.C,
    (S.ηT.mul _ _).hom ≫ₐ S.η.map (tc.mul X Y).hom ≫ₐ (fiber.app _).hom =
    (fiber.app X).hom ⊗ₐ (fiber.app Y).hom ≫ₐ
      (tg.mul _ _).hom ≫ₐ g.map (R.ηT.mul X Y).hom
  fiber_unit :
    S.ηT.unit.hom ≫ₐ S.η.map tc.unit.hom ≫ₐ (fiber.app _).hom =
    tg.unit.hom ≫ₐ g.map R.ηT.unit.hom

/-- A map of arithmetic categories. Strength is a separate predicate. -/
structure Map (R S : Arith) extends TMap R S where
  rank_eq (P : R.G) : S.rank (g P) = R.rank P
  deg_eq (X : R.C) : S.deg (c X) = R.deg X

attribute [instance] AddMap.isBundle

/-- Image bundle; generic object is definitionally `m.g A.gen`. -/
@[instance_reducible]
def AddMap.bundle (m : AddMap R S) (A : R.Bundle) : S.Bundle :=
  ⟨m.c A.obj, m.g A.gen, (m.fiber.app A.obj).trans (m.g.iso A.iso), inferInstance⟩

abbrev TMap.cT (m : TMap R S) : TFun R.C S.C := m.tc.promote
abbrev TMap.gT (m : TMap R S) : TFun R.G S.G := m.tg.promote

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
