module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Wind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable {W : WX C} {ps : List (Cut W.T)} {V : Primary} {x y : W.I} {c d : ℝ}

namespace Invoice
variable (j : W.Invoice ps V x y c d) (r : W.Rear)

abbrev movePlus (p : Nat.Primes) :=
  (W.shelf ps (r.voice V x c)).castHom (W.shelf ps (r.voice V y d))
    (.rat _) (Glass.ratTowerPlus _ p) (j.move r)

open scoped ObjLinear

/-- Jet identification. -/
theorem move_row (hx : W.Ward ps x c) (hy : W.Ward ps y d) (p : Nat.Primes)
    (u : Module.Dual ℚ_[p] (V.dR p)) :
    j.movePlus r p ≫ (hy.jetRear r V p).row u = (hx.jetRear r V p).row u := by
  exact j.more_row r p hx hy u

theorem move_col (hx : W.Ward ps x c) (hy : W.Ward ps y d) (p : Nat.Primes)
    (u : V.dR p) :
    (hx.jetRear r V p).col u ≫ j.movePlus r p =
      (hy.jetRear r V p).col u := by
  refine (hy.jetRear r V p).row_ext (fun l => ?_)
  rw [Category.assoc, move_row _ _ hx hy]; simp

/-- An isomorphism by comparison with return movement. -/
theorem isIso_move (hb : W.b.Bounded) : IsIso (j.move r) := by
  exact j.iso r hb

end Invoice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
