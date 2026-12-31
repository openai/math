module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BenchDistantMass
import OAI.NumberTheory.Langlands.Scout
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.Win.WinRoomProof

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

theorem distantMassAPI : DistantMassAPI := by
  have := boxBranchAPI
  have := Win.roomAPI
  exact ⟨fun h n m W v Q b c j α hm hb _ => h.distant n m W v Q b c j α hm hb⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
