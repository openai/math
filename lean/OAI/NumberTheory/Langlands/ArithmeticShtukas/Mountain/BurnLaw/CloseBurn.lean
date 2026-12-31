module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Burn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Propane
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.DrumLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.SummerLaw
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof

/-!
# Close burn law
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications

public theorem BurnLaw.proved : BurnLaw := by
  let := Cache.Fanfare.DrumLaw.proved
  let := Emission.Years.SummerLaw.proved
  let := haveCanvasLaw
  let := haveCastLaw
  let := DayLaw.proved
  let := PIT.Forge.DialLaw.proved
  let := Sweep.kite_closed
  let := Price.brody_closed
  exact burnLawOf

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
