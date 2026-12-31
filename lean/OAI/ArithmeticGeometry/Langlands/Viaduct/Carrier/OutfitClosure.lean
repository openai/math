module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Outfit
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Outfitting
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure

/-!
# Closure: outfit
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands
open ArithmeticIntersections Arith

public theorem outfit : Outfit := by
  have := LimitsAPI.proved
  have := DiagonalAPI.proved
  have := HaveTiltTrick.proved
  have := OptimizationAPI.proved
  have := KernelAPI.proved
  have := HaveTapeSource.proved
  have := Transverse.BaseStrongAPI.proved
  exact outfitting (fun B _ => (_root_.OAI.NumberTheory.Langlands.FundamentalCurve.scalarLevelAPI.level B).exists_witness)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
