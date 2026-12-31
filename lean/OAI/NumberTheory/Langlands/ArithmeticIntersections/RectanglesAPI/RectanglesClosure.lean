module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RectanglesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RectanglesProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

/-! Proof closure target: RectanglesAPI. Subject to closure of upstreams. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

public theorem RectanglesAPI.proved : RectanglesAPI := by
  let := LimitsAPI.proved
  let := DiagonalAPI.proved
  let := KernelAPI.proved
  exact rectanglesAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections
