module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CompareAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAlignment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RecoveryClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

attribute [local instance]
  HaveTapeSource.proved KernelAPI.proved recoveryTheory

public theorem HaveTapeCompare.proved : HaveTapeCompare := by
  constructor
  intro R _ P L L' t t' G _ _ _ _ _ _ _ _ l l' m v v'
  exact v.source_good.align_pair v'.source_good

end OAI.NumberTheory.Langlands.ArithmeticIntersections
