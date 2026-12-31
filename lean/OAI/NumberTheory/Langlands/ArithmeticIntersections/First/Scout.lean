module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
import OAI.NumberTheory.Langlands.Scout
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.Win.WinRoomProof

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

theorem scoutTheory : ScoutTheory := by
  have := boxBranchAPI
  have := Win.roomAPI
  exact scout_theory_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
