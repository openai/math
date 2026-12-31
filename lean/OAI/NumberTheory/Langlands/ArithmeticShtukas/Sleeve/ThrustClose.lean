module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Thrust
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Nozzle.ThrustRun
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteClosure

/-! # Thrust closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Filter
open scoped Water

public theorem thrust_law : ThrustLaw := by
  unfold ThrustLaw
  intro _ _ _ _
  have := DayLaw.proved
  have := PIT.Forge.DialLaw.proved
  have := Sweep.kite_closed
  intro K _ I S A _ U _ M _ b p
  exact Bronze.Spiral.Nozzle.thrust p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
