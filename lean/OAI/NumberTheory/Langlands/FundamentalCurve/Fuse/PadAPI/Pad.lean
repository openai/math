module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadProof
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI.Specialization

/-!
# Thin fusion pad input (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open Jet ArithmeticIntersections Arith

public theorem PadAPI.proved : PadAPI := by
  exact @padAPI PNT.primeTheorem KernelAPI.proved SpecializationAPI.proved SetupAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
