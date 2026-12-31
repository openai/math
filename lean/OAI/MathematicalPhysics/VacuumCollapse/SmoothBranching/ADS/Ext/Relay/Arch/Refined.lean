module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Blue

/-!
# Validity of target coordinates

A small additional interface for rendering the targets on the arch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open Ultra ZoomCalc Silo
variable [Request] [Design] [Forecast] [Block]

class Dry [Aperture] [Vista] [Bell] [Rider] : Prop where
  axis [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → Marked p.hall → (base p).Tiny Calendar.dw →
      p.hall.ann.a ≠ 0 ∧
        ∀ b, p.hall.ann.Wide
          (p.hall.ann.atDepth (mouth p.hall ^ 2 * (Rim.targetAt p.hall b).1))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
