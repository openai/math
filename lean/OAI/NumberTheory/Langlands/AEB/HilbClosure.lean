module

public import OAI.NumberTheory.Langlands.AEB.API
import OAI.NumberTheory.Langlands.AEB.Hilb.Application
import OAI.NumberTheory.Langlands.ApproxPoint.ApproxBuild
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.NumberTheory.Langlands.HilbRep.ArchCorner
import OAI.NumberTheory.Langlands.HilbRep.NonarchCorner
import OAI.RepresentationTheory.Langlands.SphericalLineClosure

/-!
# `HaveHC` unconditional
-/

namespace OAI.NumberTheory.Langlands.AEB

open RepresentationTheory.Langlands

public theorem haveHC (n : ℕ) (F : Type) [Field F] [NumberField F] : HaveHC n F := by
  have := ApproxPoint.prove
  have := hasFlath
  have := HilbRep.arch_theory
  have := HilbRep.nonarch_theory
  have := hasSphericalLine
  exact Hilb.haveHC

end OAI.NumberTheory.Langlands.AEB
