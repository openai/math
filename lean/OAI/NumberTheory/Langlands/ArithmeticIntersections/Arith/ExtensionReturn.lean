module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import Mathlib.Order.Filter.CardinalInter

/-!
# Returning along an arithmetic extension

Filter packaging of "for every set of < θ parameters" (Def. `amb:ec`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Ac

variable {R S : Arith}

/-- A return from S to R, decorated with comparison arrows back to each
original object. Comparison laws are required *eventually*
(see `ReturnFilter`), not globally; for example `backC` could be defined
by zero off a particular set of objects. -/
structure Return (m : Map R S) extends Map S R where
  strong : toMap.Strong
  backC (X : R.C) : Mor (c (m.c X)) X
  backG (X : R.G) : Mor (g (m.g X)) X

/-- Return property. Use `filter_upwards` to talk about returns sufficiently far out:
no need to track parameter diagrams. As usual, once the desired eventual property
is reached, apply `.exists`. -/
structure ReturnFilter (m : Map R S) (θ : Cardinal.{0}) where
  l : Filter (Return m)
  neBot : l.NeBot
  inter : CardinalInterFilter l θ
  isoC (X) : ∀ᶠ r in l, (r.backC X).IsIso
  isoG (X) : ∀ᶠ r in l, (r.backG X).IsIso
  naturalC {X Y} (f : Mor X Y) :
    ∀ᶠ r in l, r.c.map (m.c.map f) ≫ₐ r.backC Y = r.backC X ≫ₐ f
  naturalG {X Y} (f : Mor X Y) :
    ∀ᶠ r in l, r.g.map (m.g.map f) ≫ₐ r.backG Y = r.backG X ≫ₐ f
  mulC (X Y) : ∀ᶠ r in l,
    (r.tc.mul _ _).hom ≫ₐ r.c.map (m.tc.mul X Y).hom ≫ₐ r.backC _ = r.backC X ⊗ₐ r.backC Y
  mulG (X Y) : ∀ᶠ r in l,
    (r.tg.mul _ _).hom ≫ₐ r.g.map (m.tg.mul X Y).hom ≫ₐ r.backG _ = r.backG X ⊗ₐ r.backG Y
  unitC : ∀ᶠ r in l,
    r.tc.unit.hom ≫ₐ r.c.map m.tc.unit.hom ≫ₐ r.backC _ = aid _
  unitG : ∀ᶠ r in l,
    r.tg.unit.hom ≫ₐ r.g.map m.tg.unit.hom ≫ₐ r.backG _ = aid _
  fiber (X) : ∀ᶠ r in l,
    (r.fiber.app _).hom ≫ₐ r.g.map (m.fiber.app X).hom ≫ₐ r.backG _ = R.η.map (r.backC X)

attribute [instance] ReturnFilter.neBot ReturnFilter.inter

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
