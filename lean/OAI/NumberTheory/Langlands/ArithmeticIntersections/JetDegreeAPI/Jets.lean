module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetDegreeAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure

/-!
Proof closure target: JetDegreeAPI.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem JetDegreeAPI.proved : JetDegreeAPI := by
  let := KernelAPI.proved
  let := Arith.ChargeTensorAPI.proved
  exact JetDegreeAPI.of_kernel

end OAI.NumberTheory.Langlands.ArithmeticIntersections
