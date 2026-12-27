module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WindowSteps
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Grow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Grow

/-!
# Defining equation for use within the leg implementation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

variable (s : W.Step V) (t : V.Step U)
variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I} {z : U.α → Wrd U.I}

theorem txnTo_eq (hx : W.Valid x) (e : s.word x = y) :
    s.txnTo hx e = s.rawTxn hx e := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step
