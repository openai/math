module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PortalAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian

/-!
# Étale comparison on a monochrome piece
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw.Sheet
open P4 P2 Common

variable {C : Context} {D E : Sheet C} {a b : Spokes} {c d : ℝ}

/-- Assume transition Galois action (at this precision)
and Gaussian parity constant, given by g. Then the deck
transition is scalar transition followed by this action. -/
lemma portal_clear
    (h : Pass D E a b) (w : a.CanSwitch b c d)
    (A : Primary) (p n) (g : GQ)
    (color : ∀ x : Paint, Good b x →
      let r := x b.root * (x a.root)⁻¹
      (A.obj.ice p n).spin r = (A.obj.ice p n).spin g ∧ gaussChar r = gaussChar g) :
    D.portal a A c p n ≫ D.deckRes E a b A c d p n =
      D.shift E a b (A.obj.floe p n) ≫ E.coeff b ((A.obj.ice p n).spin g) ≫
      E.portal b A d p n := by
  (rw [portal_eq_gate,portal_eq_gate]; exact gate_clear h w A p n g color)

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
