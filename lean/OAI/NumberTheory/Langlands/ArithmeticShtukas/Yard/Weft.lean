module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Courier.Sash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Ribbon.Tambour
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Gear orientations on the loom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]

namespace Passage
variable (q : Passage)
namespace Ribbon
variable {q} {X Y Z : q.N} {X' Y' Z' : q.N'}
variable (a : q.Ribbon X X') (b : q.Ribbon Y Y') (c : q.Ribbon Z Z')

lemma lines_zero : a.Lines b 0 0 := by simp [Lines]

lemma lines_braid :
    (a.weave b).Lines (b.weave a) (tBraid ..).hom (tBraid ..).hom := by
  rw [Lines,q.F_braid]
  exact (tBraid_nat a.iso.hom b.iso.hom).symm

end Ribbon
end Passage
namespace Courier
open Passage Passage.Ribbon PIT Supply
variable (q : Courier)

abbrev row (A : Tokens) := q.whorl (deg A)

lemma lines_book (A B C : Tokens) :
    ((q.row A).weave (q.row B)).Lines (q.row C) (q.R.book.mul A B C) (q.R'.book.mul A B C) := by
  dsimp only [Graded.book]
  split
  · exact q.gear_mul _
  · exact lines_zero ..

section
variable {N : Ac.{0}} [Tensor N] (R : Graded N Grade) (X : N) (g h : Grade)
omit [Wires.ExtensionKit]

def bias : Mor (R.v g ⊗ₒ X) (X ⊗ₒ R.v h) := by
  classical
  exact (tBraid _ _).hom ≫ₐ
    if e : g = h then X ◁ₐ ((congrArg R.v e).rec (aid _) : Mor (R.v g) (R.v h)) else 0

end

lemma lines_bias (X : q.N) (g h : Grade) :
    ((q.whorl g).weave (q.straight X)).Lines (q.sliver X h)
      (bias q.R X g h) (bias q.R' (q.img X) g h) := by
  apply (lines_braid ..).seq

  split
  · subst h
    exact (q.whorl g).lines_id.wl _
  · exact lines_zero ..

section
variable {B : Bench} (R : Graded B.N Grade)

def addCoin (A D H : Tokens) (g : Coin B (R.book.v D)) : B.Arr (R.book.v A) (R.book.v H) :=
  B.F.map (tRUnit _).inv ≫ₐ B.A.wl _ g ≫ₐ B.F.map (R.book.mul A D H)

end

lemma sews_coin (A D H : Tokens) {g g'} (f : q.one.Sews (q.row D) g g') :
    (q.row A).Sews (q.row H) (addCoin q.R A D H g) (addCoin q.R' A D H g') :=
  (q.row A).lines_runit_inv.active.seq ((f.wl (q.row A)).seq (q.lines_book A D H).active)

end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
