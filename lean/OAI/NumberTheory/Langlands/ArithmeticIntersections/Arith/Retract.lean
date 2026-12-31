module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ETFun
public import Mathlib.Order.Filter.CountableInter

/-!
# Germ maps and retractions

For diagonal realization and large extensions we want a weaker notion of
return than a filter of actual returns (`ReturnFilter`). Here we allow the
axioms of each return to hold only eventually, but use a countably complete
filter. Thus countable diagrams return (via `filter_upwards`,
`eventually_all`, etc.).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Filter

/-- Eventual map, preserving ordinary transforms. -/
structure EMap {I : Type} (l : Filter I) (R S : Arith) where
  c : ETFun l R.C S.C
  g : ETFun l R.G S.G
  exactC : c.Exact
  exactG : g.Exact
  fiber (X : R.C) (i) : Mor (S.η (c X i)) (g (R.η X) i)
  iso_fiber (X) : ∀ᶠ i in l, (fiber X i).IsIso
  fiber_nat {X Y} (f : Mor X Y) : ∀ᶠ i in l,
    S.η.map (c.map f i) ≫ₐ fiber Y i = fiber X i ≫ₐ g.map (R.η.map f) i
  fiber_mul (X Y) : ∀ᶠ i in l,
    (S.ηT.mul _ _).hom ≫ₐ S.η.map (c.mul X Y i) ≫ₐ fiber _ i =
      fiber X i ⊗ₐ fiber Y i ≫ₐ g.mul _ _ i ≫ₐ g.map (R.ηT.mul X Y).hom i
  fiber_unit : ∀ᶠ i in l,
    S.ηT.unit.hom ≫ₐ S.η.map (c.unit i) ≫ₐ fiber _ i =
      g.unit i ≫ₐ g.map R.ηT.unit.hom i
  rank (P) : ∀ᶠ i in l, S.rank (g P i) = R.rank P
  deg (X) : ∀ᶠ i in l, S.deg (c X i) = R.deg X
  bundle (X : R.C) [IsBundle X] : ∀ᶠ i in l, IsBundle (c X i)
  tilt (A : R.Bundle) (x : ℝ) : ∀ᶠ i in l, ∀ [IsBundle (c A.obj i)],
    (Bundle.of (c A.obj i)).tiltSup [] x = A.tiltSup [] x

variable {R S : Arith}

/-- Eventual retraction through an extension. -/
structure ERet {I : Type} (l : Filter I) (m : Map R S) extends EMap l S R where
  backC (X : R.C) (i) : Mor (c (m.c X) i) X
  backG (X : R.G) (i) : Mor (g (m.g X) i) X
  isoC (X) : ∀ᶠ i in l, (backC X i).IsIso
  isoG (X) : ∀ᶠ i in l, (backG X i).IsIso
  naturalC {X Y} (f : Mor X Y) :
    ∀ᶠ i in l, c.map (m.c.map f) i ≫ₐ backC Y i = backC X i ≫ₐ f
  naturalG {X Y} (f : Mor X Y) :
    ∀ᶠ i in l, g.map (m.g.map f) i ≫ₐ backG Y i = backG X i ≫ₐ f
  mulC (X Y) : ∀ᶠ i in l,
    c.mul _ _ i ≫ₐ c.map (m.tc.mul X Y).hom i ≫ₐ backC _ i = backC X i ⊗ₐ backC Y i
  mulG (X Y) : ∀ᶠ i in l,
    g.mul _ _ i ≫ₐ g.map (m.tg.mul X Y).hom i ≫ₐ backG _ i = backG X i ⊗ₐ backG Y i
  unitC : ∀ᶠ i in l, c.unit i ≫ₐ c.map m.tc.unit.hom i ≫ₐ backC _ i = aid _
  unitG : ∀ᶠ i in l, g.unit i ≫ₐ g.map m.tg.unit.hom i ≫ₐ backG _ i = aid _
  back_fiber (X) : ∀ᶠ i in l,
    fiber _ i ≫ₐ g.map (m.fiber.app X).hom i ≫ₐ backG _ i = R.η.map (backC X i)

/-- Admits a germ retraction along a countably complete filter. -/
def Map.HasRet (m : Map R S) : Prop :=
  ∃ (I : Type) (l : Filter I), l.NeBot ∧ CountableInterFilter l ∧ Nonempty (ERet l m)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
