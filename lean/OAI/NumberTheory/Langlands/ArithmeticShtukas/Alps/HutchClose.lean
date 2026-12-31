module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hearth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Kiln
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.LatchClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.NickelClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.ClosingClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PrizeClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.RadishClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.DrydockClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.HiltClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications

attribute [local instance]
  latchKit nickelSummons closingSummons prizeSummons radishSummons drydockKit hilt
  PIT.Forge.DialLaw.proved haveCanvasLaw haveCastLaw sealLaw

theorem hutchKit : HutchKit := by
  exact ⟨fun sep σ => kiln sep σ⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
