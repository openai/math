module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.BUP.UltraMain

/-! Closure of bounded ultraproduct law. -/

namespace OAI.NumberTheory.Langlands.BUP

public theorem law_closed : Law := by
  have := DG.roofLaw
  exact law

end OAI.NumberTheory.Langlands.BUP
