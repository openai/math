module

public import OAI.NumberTheory.Langlands.HarmonicCoeff
public import OAI.NumberTheory.Langlands.HilbRep.FlowLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import Mathlib.LinearAlgebra.Trace

/-!
# Coefficient-flow interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K] (H : Harmonic K)

namespace Harmonic

open Schatten

variable (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

/-- Supertrace of the integrated flow. -/
def supertrace (h : ℝ → ℂ) : ℂ :=
  trace ((H.flow 0 B E).integrate h) -
    trace ((H.flow 1 B E).integrate h) +
      trace ((H.flow 2 B E).integrate h)

end Harmonic

namespace FundamentalCurve

open scoped ContDiff

/-- P2 flow laws. -/
class FlowLaws [MeasurableSpace K] [Wave K] : Prop where
  law (d) (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E] :
    E.Unitary → (H.flow d B E).FlowLaw (Harmonic.weight d)
  supertrace (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E] :
    E.Unitary → ∀ {h : ℝ → ℂ}, ContDiff ℝ ∞ h → HasCompactSupport h →
      H.supertrace B E h =
        Wave.Lsub B (fun z => h z.1.toAdd * LinearMap.trace ℂ E (E.ρ z⁻¹).toLinearMap)

end FundamentalCurve

end OAI.NumberTheory.Langlands
