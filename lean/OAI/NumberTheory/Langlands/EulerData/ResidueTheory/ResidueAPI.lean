module

public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.EulerData.Trace

/-!
# Readout of divisor from spectral trace
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands


open scoped Classical ContDiff

namespace EulerData

open Analysis.Langlands

/-- Identification of the divisor. Here continuation and FE are already known;
we don't impose order bounds or discreteness of the weights. -/
class ResidueTheory : Prop where
  readout {K : Type} [Field K] [NumberField K] {D : EulerData K}
    (hc : D.HasContinuation) {ε : ℂˣ} (he : D.HasFE ε)
    (p : Multiset (ℂ × ℂ)) (w : ℝ → ℂ)
    (hw : ∃ n : ℕ, Summable (fun t ↦ ‖w t‖ / (1 + |t|)^n))
    (trace : ∀ h, ContDiff ℝ ∞ h → HasCompactSupport h →
      D.trace h = Explicit.polarTerm p h + ∑' t, w t * angFT h t)
    (z : ℂ) :
    -(D.completed.ord (1/2 + z) : ℂ) =
      (p.map (fun i ↦ if i.1 = z then i.2 else 0)).sum + if z.re = 0 then w z.im else 0

end EulerData
end OAI.NumberTheory.Langlands
