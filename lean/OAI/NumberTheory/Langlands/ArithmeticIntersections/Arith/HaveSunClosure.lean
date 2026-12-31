module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.RevalueClosure
import OAI.NumberTheory.Langlands.LMS.Close
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem haveSys : HaveSys := by
  have := LMS.completionTheory.{0}
  exact HaveSys.make

theorem haveSun : HaveSun := by
  have := haveSys
  have := HaveCanSpec.proved
  exact HaveSun.make

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
