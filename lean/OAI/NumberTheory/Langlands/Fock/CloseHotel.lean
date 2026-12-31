module

public import OAI.NumberTheory.Langlands.Fock.Prism

import OAI.NumberTheory.Langlands.Fock.HotelClosure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.Probe.FrontClosure
import OAI.NumberTheory.Langlands.Probe.BankClosure

/-! Close the hotel APIs. -/

namespace OAI.NumberTheory.Langlands.Fock

attribute [local instance]
  DG.moritaLaw
  BUP.law_closed
  Probe.frontAPI_closed
  Probe.bankAPI_closed

public theorem HotelLaw.proved : HotelLaw := by
  exact hotel_assembly

public theorem PrismLaw.proved : PrismLaw := by
  exact prism_assembly

end OAI.NumberTheory.Langlands.Fock
