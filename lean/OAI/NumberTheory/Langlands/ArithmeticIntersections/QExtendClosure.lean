module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.VoyageClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Extend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.LMS.JClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

attribute [local instance]
  voyageOverAPI Arith.HaveCanSpec.proved LMS.jTheory

public theorem qExtendAPI : QExtendAPI := by
  exact extendOne

end OAI.NumberTheory.Langlands.ArithmeticIntersections
