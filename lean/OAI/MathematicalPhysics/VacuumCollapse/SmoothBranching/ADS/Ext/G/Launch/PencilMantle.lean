module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPayload

/-!
# Nondegeneracy estimate at launch

Part of the reflecting proof. We prove this separate from the
pencil construction itself, since only a few of its hypotheses
are needed: the comparison of the metrics on the near and far
portions of the lane, and that of the pilot with unit Schwarzschild.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Screen

variable [Request] [Design] [Block] [Loom]

/-- Pointwise nondegeneracy on the full leg interval. -/
class Mantle : Prop where
  test {S : Pulse.Stage} {g₀ g : Lab.LabTen} {pilot : Pilot} :
    Pulse.Payload S g₀ g pilot →
    BoundAF pilot.width 2 1 (s 260) (pilot.g - schwarz 1) →
    ∀ θ t χ n, χ ∈ Pulse.lane S.w →
      let G := S.on g θ t χ n
      G.det < 0 ∧ ExactPrice 0 G.det ∧ Price 0 G ∧ Price 0 G⁻¹

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
