module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.MapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.MapClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarOffset.ScalarClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

instance : ETape.MapTheory := by
  exact ETape.MapTheory.proved

instance : Mixed.ScalarOffset := by
  exact Mixed.ScalarOffset.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections
