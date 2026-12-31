module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Safe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasTheater

/-!
# Shadow geometry for pre-box regularity

We need the underlying **raw** geometry of the packets to have simple
backward sweeps for the early and lateral collars of each focusing box.
The geometry data here are standard at the calibration level. They need
not have unlimited smoothness internally; the desk estimates give every
fixed finite order. Thus we can first get constants in the finite-order
sweep estimate, then apply it with the actual slow-profile operator.

See PRS III.H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

open Ultra

/-- Calibrated geometry with safe sweeps; the packets have the actual
optical widths, and vertices are close even at this level. -/
structure ShadowData (w : Theater) (W : Hy Way) : Prop where
  std : Ultra.Std 1 W
  safe : Ev W.Safe
  raw : Ev (W.g = w.anchor.raw)
  ticks : Ev (W.ticks = w.site.ticks)
  has : Ev (W.has = w.site.way.has)
  width : Ev (∀ i, W.has i → W.w i = w.site.w i)
  node (i : Hy UnitID) : Ev (W.has i) →
    dist (W.node i) (w.site.node i) ≺[Budget.level 1] 1

def Shadow (w : Theater) : Prop := ∃ W : Hy Way, ShadowData w W

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater
