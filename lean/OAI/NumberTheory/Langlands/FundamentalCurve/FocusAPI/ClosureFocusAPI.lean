module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FocusAPI.RenewalFocusAPI
import OAI.NumberTheory.Langlands.FocusProof
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI

/-! # Renewal closure: FocusAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

theorem FocusAPI.proof : FocusAPI := by
  let := SetupPricesAPI.proof
  exact FocusAPI.of_prices

end OAI.NumberTheory.Langlands.FundamentalCurve
