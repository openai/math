module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrescribedAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssemblyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.FieldMesoClosure
import OAI.NumberTheory.Langlands.Tensor.EuclideanClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- Theorem `exist:prescribed`. -/
public theorem exists_prescribed : ExistsPrescribed := by
  have := Sep.fieldMeso Tensor.euclideanBasic
  exact Sep.exists_prescribed_of Sep.assemblyAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections
