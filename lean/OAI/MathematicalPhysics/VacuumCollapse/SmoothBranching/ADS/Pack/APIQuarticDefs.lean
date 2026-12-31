module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreBridge

/-!
# The actual resonant operator, for the packet estimates

The quartic B is read from `actualB` of the real theory, with a normalization:
divide by 2 qOpt (so our normalization gives optical symbol F/2).
In particular it already projects all four inputs onto charge −4.
Uses action norm as in `WBase.Normal`.

Use soft inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom] [OptNorm] [SecNorm]

/-- Actual quartic, normalized. Uses the representatives of the packets as
Schwartz functions; the result doesn't depend on the choice. -/
def B (x y z w : WallOsc) : KC :=
  ofZ KC (actualB (rapRep x) (rapRep y) (rapRep z) (rapRep w) / (2*qOpt : ℂ))

/-- Open-leg contraction of B. -/
def G3 (x y z : WallOsc) : WallOsc :=
  Classical.epsilon fun g => Pos g ∧ ∀ w, SoftZ w → kip2 w g = B x y z w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
