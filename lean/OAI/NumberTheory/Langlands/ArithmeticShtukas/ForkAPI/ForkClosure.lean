module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Proof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SharpAPI.Sharp
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI.Specialization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.Base.HaveDual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Dual

/-!
# Tuning fork (closure)
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith Mixed FundamentalCurve Jet

public theorem ForkAPI.proved : ForkAPI := by
  exact @Fork.forkAPI SetupAPI.proved scalarLevelAPI KernelAPI.proved MotionAPI.proved
    TangentAPI.proved EvalSimplex.proved PNT.primeTheorem OptimizationAPI.proved
    SharpAPI.proved SpecializationAPI.proved HaveTiltTrick.proved Base.haveDual
    Mixed.Finish.dualSpindleAPI

end OAI.NumberTheory.Langlands.ArithmeticShtukas
