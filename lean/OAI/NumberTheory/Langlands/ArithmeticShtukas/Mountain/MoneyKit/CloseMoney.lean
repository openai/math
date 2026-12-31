module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.MoneyKit.Money
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.BurnLaw.CloseBurn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseTravel
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure

/-!
# Closing the money kit
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Emission

public theorem MoneyKit.proved : MoneyKit := by
  exact ⟨travelKit, BurnLaw.proved, roundOk, reroleOk⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
