module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.EditionRaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXClosurePool
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

/-!
# Stock closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem weaver : Weaver := by
  have := assemblyAPI
  have := Arith.haveGroupingKit
  exact weaver_of

theorem jointStock [Arith.HaveSun] : JointStock := by
  have := BX.editionPoolAPI
  have := weaver
  exact jointStock_of

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
