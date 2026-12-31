module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Local
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FinHub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SpecWin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LocalClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AggClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WinClose

/-!
# Average closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem avgHubAPI : Avg.HubAPI := by
  let := haveSpecWin
  exact Mixed.avgHubAPI

theorem locAPI : Agg.LocAPI := by
  let := haveSpecWin
  let := windowAPI
  let := aggAPI
  exact Mixed.locAPI

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
