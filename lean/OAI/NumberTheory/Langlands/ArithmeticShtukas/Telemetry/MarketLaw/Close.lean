module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Market
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Pay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseTravel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.BurnLaw.CloseBurn

/-! Lane market closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

public theorem MarketLaw.proved : MarketLaw := by
  let := Mountain.travelKit
  let := Mountain.BurnLaw.proved
  exact MarketLaw.of

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
