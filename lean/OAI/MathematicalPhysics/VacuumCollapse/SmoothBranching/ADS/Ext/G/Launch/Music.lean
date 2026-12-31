module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilPassage

/-!
# Availability of unary waves

Reflecting proof (ADS G end). At arbitrarily high frequencies,
we can make any one wave. More precisely, the calculation can
be taken over all recipes (in particular across pulse parameters),
with a common bound on losses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

variable [Wire] [Capsule]

/-- Label for the optical reduction, in pulse units. -/
def pitchLabel (σ : Bool) (ξ : Dial) (θ : Phase) (x : KV 4) : K :=
  Wire.change σ true ξ θ x 0

open Filter in
class RibbonTheory : Prop where
  music : ∃ C, 0 < C ∧ ∀ᶠ J in atTop, ∃ w : Ribbon, w.Good J C pitchLabel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
