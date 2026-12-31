module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinFullTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem enMin : EnMin := by
  exact enMin_of haveSun HaveTiltTrick.proved EvalRank.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
