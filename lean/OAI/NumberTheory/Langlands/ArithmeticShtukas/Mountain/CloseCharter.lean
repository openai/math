module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cableway

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Hostelry
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseAlpine
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.CloseOpening
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.TravelLaw.CloseTravel
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.OvertoneLaw

/-!
# Closure wiring for charters
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications

attribute [local instance]
  PavingLaw.proved
  haveCanvasLaw haveCastLaw DayLaw.proved PIT.Forge.DialLaw.proved
  Sweep.weir_closed Emission.bareDepotLaw Emission.enlargeOk
  Cache.PlusLaw.proved Cache.Gear.TravelLaw.proved Cache.Fanfare.OvertoneLaw.proved
  passportLaw

theorem CharterLaw.proved : CharterLaw := by
  exact charterLaw

theorem CablewayLaw.proved : CablewayLaw := by
  have := CharterLaw.proved
  exact cablewayLaw Cache.Reef.ReefLaw.proved

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
