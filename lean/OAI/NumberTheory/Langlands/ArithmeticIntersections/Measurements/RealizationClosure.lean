module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RecoveryStatement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Realize

/-! RealizationAPI holds. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

theorem realizationAPI : RealizationAPI := by
  constructor
  intro I R _ c J hJ T L _ _ s l
  exact realize hJ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
