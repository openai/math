module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp.Temperature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Wake.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveDusk

/-!
# Ward identities for emission sweeps

Contract for rotating the action on emission packets (`ADS demit`).
In particular, no real-argument analytic continuation of the fully
solved emission is required here. The result holds on sweeps:
families of formally computed responses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

class Theory [Request] [Design] [Forecast] : Prop where
  existence [Zoom] {b : Pict.House} {u : Fan.Ash b.active} {f} {q}
      {w : Wave.Sweep b f} {r : Rate f} :
    w.Valid u q → r.Valid →
    ∃ T : Temperature f, ∀ {a}, Wave.Rail.Ready a →
      T.Law r b.u a
        (Wake.g f b w.slate (w.y a)) (Wake.r f b w.slate (w.y a))
        (Wake.Earn f b w.slate (w.y a))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp
