module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Alpine

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Bearing
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.Price.BrodyProof

/-!
# Closure wiring for Alpine
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications

attribute [local instance]
  havePackLaw haveCanvasLaw haveCastLaw DayLaw.proved
  PIT.Forge.DialLaw.proved Sweep.kite_closed
  Price.brody_closed
  Emission.bareDepotLaw Emission.enlargeOk Emission.enlargeSquareOk
  pavilion

theorem BearingLaw.proved : BearingLaw := by
  exact bearingLaw

theorem PavingLaw.proved : PavingLaw := by
  exact pavingLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
