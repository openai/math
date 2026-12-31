module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Focus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Rat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle

/-!
# Focused interpretation on the rational category

As for bundles, strictly compositional. Same formulas as in
`Rat` with a cache override on objects.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap

@[expose] public noncomputable section

open scoped Ac

variable {R S T : Arith} {m n : TMap R S}

namespace Focus

variable (f : Focus m)

theorem rat {A B : R.Bundle} {h : Mor A.gen B.gen} (r : A.Rat B h) :
    (f.bundle A).Rat (f.bundle B) (m.g.map h) := by
  rw [Subsingleton.elim f m.focus]
  exact m.rat r

theorem rat_mul (A B : R.Bundle) :
    ((f.bundle A).tensor (f.bundle B)).Rat (f.bundle (A.tensor B))
      (m.tg.mul A.gen B.gen).hom := by
  rw [Subsingleton.elim f m.focus]
  exact m.rat_mul ..

theorem rat_unit : S.unit.Rat (f.bundle R.unit) m.tg.unit.hom := by
  rw [Subsingleton.elim f m.focus]
  exact m.rat_unit

@[implicit_reducible]
def ratT : TFun R.RatCat S.RatCat where
  obj A := (f.bundle A).inRat
  map h := (f.rat (Bundle.rat_arrow h)).arrow
  map_aid A := rat_faithful (m.g.map_aid (R.ratClass.gen A))
  map_seq a b := rat_faithful (m.g.map_seq (R.ratClass.gen.map a) (R.ratClass.gen.map b))
  map_add a b := rat_faithful (m.g.map_add (R.ratClass.gen.map a) (R.ratClass.gen.map b))
  mul A B := (f.rat_mul A B).iso
  unit := f.rat_unit.iso
  mul_nat a b := rat_faithful (m.tg.mul_nat (R.ratClass.gen.map a) (R.ratClass.gen.map b))
  assoc A B C := rat_faithful (m.tg.assoc
    (R.ratClass.gen A) (R.ratClass.gen B) (R.ratClass.gen C))
  braid A B := rat_faithful (m.tg.braid (R.ratClass.gen A) (R.ratClass.gen B))
  lunit A := rat_faithful (m.tg.lunit (R.ratClass.gen A))
  runit A := rat_faithful (m.tg.runit (R.ratClass.gen A))

theorem seq_ratT {p : TMap S T} (g : Focus p) :
    (f.seq g).ratT = f.ratT.seq g.ratT := rfl

theorem focus_ratT (m : TMap R S) :
    m.focus.ratT = m.ratT := rfl

theorem id_ratT :
    (id R).ratT = TFun.id R.RatCat := rfl

end Focus

theorem Iso.focus_bundle_map (i : m.Iso n) (f : Focus m) (g : Focus n) (A : R.Bundle) :
    (f.bundle A).map (g.bundle A) (i.c.app A.obj).hom = (i.g.app A.gen).hom := by
  rw [Subsingleton.elim f m.focus, Subsingleton.elim g n.focus]
  exact i.square.bundle_map A

theorem Iso.focus_rat (i : m.Iso n) (f : Focus m) (g : Focus n) (A : R.Bundle) :
    (f.bundle A).Rat (g.bundle A) (i.g.app A.gen).hom := by
  rw [← i.focus_bundle_map f g A]
  exact Bundle.rat_map ..

/-- Induced comparison; components the given generic components.
Again this definitional property handles whiskering. -/
def Iso.ratTI (i : m.Iso n) (f : Focus m) (g : Focus n) :
    TI f.ratT g.ratT where
  app A := (i.focus_rat f g A).iso
  natural h := rat_faithful (i.g.natural (R.ratClass.gen.map h))
  mul A B := rat_faithful (i.g.mul (R.ratClass.gen A) (R.ratClass.gen B))
  unit := rat_faithful i.g.unit

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap
