module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Offer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.FeedClosure

/-!
# Spindle closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem haveSpindle : HaveSpindle := by
  cases feed
  exact Mixed.haveSpindle

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
