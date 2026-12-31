module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Sure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pose

/-!
# Aiming the compact patches

Reflecting proof (ADS chapter G). The compact analyticity condition
of `Sure` uses a fixed pivot `Lens.tri`, but is insensitive to motion of
this pivot by less than the pilot width. This helps handle varying dials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen

class ViewTheory [Request] [Design] [Block] [Beacon] : Prop where
  compact [Lens] {A : Type} [Arcs A] {Q : KMat 3 3} {f : KV 4 → A} :
    Price 0 Q → Price 0 Lens.tri → High Beacon.pilot.width (Q - Lens.tri) →
    (Pose.Around Beacon.pilot.width Q f ↔ CompactHol f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
