module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.MountainAPI.LandAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.PlainClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KernelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairClosure
import OAI.NumberTheory.Langlands.SingularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow.Peak

/-! # Land closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

public theorem mountainAPI : MountainAPI := by
  have := kernelAPI
  have := pairAPI.{0}
  exact Snow.peak Junction.plainTheorem (by intros; infer_instance)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
