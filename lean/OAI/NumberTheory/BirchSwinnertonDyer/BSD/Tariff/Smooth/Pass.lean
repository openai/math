module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Handoff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth.Final


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth

open BSDSpec.Trace

theorem oneCount : OneCount := by
  exact oneCount_impl

theorem picStep : PicStep := by
  exact picStep_impl

theorem traceStep (K : Type) [Field K] [NumberField K] [Places K]
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : TraceStep (standard K) ℓ := by
  exact traceStep_impl K ℓ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth
