module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardColumns
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardNegative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardNegative

/-!
# Defining equation for use within the leg implementation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W : WX C} {ps : List (Cut W.T)} {x : W.I} {c : ℝ}

lemma jetNegRear_eq (h : W.Ward ps x c) (r : W.Rear) (V : Primary) (p : Nat.Primes) :
    h.jetNegRear r V p = h.arc p r V := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward
