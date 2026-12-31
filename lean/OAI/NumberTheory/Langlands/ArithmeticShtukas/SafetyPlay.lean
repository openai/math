module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SafetyKit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SafeMotion
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny.SunExpress

/-!
# Apply the safety proofs to streets
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications
open scoped MotionKit

lemma streetSafetyKit [MotionKit] : StreetSafetyKit where
  safe v hS := {
    road := (v.rush hS _ _).byRoad_eq
    motion := Maker.ByMotion.unique (v.express hS _).toTransit
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas
