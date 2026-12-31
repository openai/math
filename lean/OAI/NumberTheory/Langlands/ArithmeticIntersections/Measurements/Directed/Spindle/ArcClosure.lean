module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Plan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.ArcProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.PlainClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KernelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairClosure
import OAI.NumberTheory.Langlands.SingularClosure

/-! Arc curvature and star motion closure. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

public theorem arcBoth : ArcBoth := by
  exact @arcBoth_of kernelPlusAPI pairAPI Junction.plainTheorem (by intros; infer_instance)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
