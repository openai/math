module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.FocusRat

/-!
# Quotient comparison

Compatibility of coherent/rational projections with comparisons,
including on the quotient map.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap

@[expose] public noncomputable section

open scoped Ac

variable {R S T : Arith} {m n : TMap R S}

namespace Focus

variable (f : Focus m)

theorem rat_fiber (X : R.C) :
    (S.ratBundle (m.c X)).Rat (f.bundle (R.ratBundle X)) (m.fiber.app X).hom := by
  rw [Subsingleton.elim f m.focus]
  exact m.rat_fiber X

/-- Square is the given comparison on fibers, considered as code arrows. -/
def quotientSquare : TI (m.cT.seq S.toRatT) (R.toRatT.seq f.ratT) where
  app X := (f.rat_fiber X).iso
  natural u := rat_faithful (m.fiber.natural u)
  mul X Y := rat_faithful (m.fiberTI.mul X Y)
  unit := rat_faithful m.fiberTI.unit

theorem quotientSquare_seq {p : TMap S T} (g : Focus p) (X : R.C) :
    ((f.seq g).quotientSquare.app X).hom =
      (g.quotientSquare.app (m.c X)).hom ≫ₐ g.ratT.map (f.quotientSquare.app X).hom :=
  rfl

theorem quotientSquare_id (X : R.C) :
    ((id R).quotientSquare.app X).hom = aid (R.toRatT X) := rfl

end Focus
theorem Iso.quotientSquare (i : m.Iso n) (f : Focus m) (g : Focus n) (X : R.C) :
    S.toRat.map (i.c.app X).hom ≫ₐ (g.quotientSquare.app X).hom =
      (f.quotientSquare.app X).hom ≫ₐ ((i.ratTI f g).app (R.toRat X)).hom :=
  rat_faithful (i.fiber X)

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap
