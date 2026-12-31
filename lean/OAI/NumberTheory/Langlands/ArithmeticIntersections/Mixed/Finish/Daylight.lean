module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DaylightAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Daylight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXClosure
import OAI.NumberTheory.Langlands.Base.HaveHome

/-!
# Daylight closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem daylightAPI : DaylightAPI := by
  let := assemblyAPI
  let := BX.theory
  let := Base.haveHome
  exact Mixed.hasDaylight

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
