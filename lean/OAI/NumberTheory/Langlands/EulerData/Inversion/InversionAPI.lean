module

public import OAI.NumberTheory.Langlands.Oscillation
public import OAI.NumberTheory.Langlands.IsWeilTest.WeilTestDefs
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.EulerData.Trace

/-!
# Half explicit formula on a right vertical line
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands


namespace EulerData

open Analysis.Langlands

/-- Right vertical inversion principle. -/
class Inversion : Prop where
  half {K : Type} [Field K] [NumberField K] {D : EulerData K}
    (hc : D.HasContinuation) {h} (ht : IsWeilTest h) :
      ∀ᶠ σ : ℝ in atTop,
        HasIntegralValue volume
          (fun t : ℝ ↦ -logDeriv D.completed (1/2+(σ+I*t)) * laplace h (σ+I*t))
          (2 * π * D.half h)

end EulerData
end OAI.NumberTheory.Langlands
