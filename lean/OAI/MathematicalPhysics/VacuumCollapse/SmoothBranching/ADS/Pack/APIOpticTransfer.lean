module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Symbol

/-!
# The optical potential and its realization over the reals

In ADS qquartic the expectation in a wave of the optical symbol governs
the second-order delay. We use the exact transfer law here to identify
that expectation with (twice) `optic` modulo errors of arbitrary price.

The key is to use the plane cutoff form of the symbol. It can be
transferred even on the axes; its limit against a Wigner function
transfers too by a quantitative estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra

class OpticTransferTheory : Prop where
  /-- Compatibility with the real Wigner-symbol pairing. Applies to all
  soft kets and bras and at any probe. -/
  optic [Zoom] {a b : WallOsc} {x y : Hy GravOsc}
    (hra : RapLift a x) (hrb : RapLift b y) (ha : SoftZ a) (hb : SoftZ b)
    {Z : Zond} {w : Hy Delay.Tw} (hr : Reads Z w) :
    Reads (2 * optic a b Z) (Delay.expect w x y)

namespace RapLift
export OpticTransferTheory (optic)
end RapLift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
