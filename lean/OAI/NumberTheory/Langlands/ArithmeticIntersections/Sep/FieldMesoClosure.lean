module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.FieldMeso
public import OAI.NumberTheory.Langlands.Tensor.EuclideanHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SharedClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Spin.Field
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssemblyMain

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

theorem fieldMeso (ef : Tensor.EuclideanBasic) : FieldMeso := by
  cases spine with
  | mk supply => exact Spin.fieldMeso ef supply (by intro _; apply assembly)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
