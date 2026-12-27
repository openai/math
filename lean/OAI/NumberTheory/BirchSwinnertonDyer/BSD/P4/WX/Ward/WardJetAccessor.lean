module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardColumns
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet

/-!
# Defining equation for use within the leg implementation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P2 BSD.SharedCat

namespace BSD.P4.WX.Ward

variable {C : Context} {W : WX C} {ps : List (Cut W.T)} {x : W.I} {c : ℝ}

lemma jetRear_eq (h : W.Ward ps x c) (r : W.Rear) (V : Primary) (p : Nat.Primes) :
    h.jetRear r V p = h.bow p r V := by
  rfl

end BSD.P4.WX.Ward

end OAI.NumberTheory.BirchSwinnertonDyer
