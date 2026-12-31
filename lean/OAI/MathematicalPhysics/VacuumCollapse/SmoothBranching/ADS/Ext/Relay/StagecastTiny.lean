module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two.Core

/-!
# Grain smallness for polar moments

See `Grain`. In choosing the grain, one of the requirements
is smallness compared with a universal radius.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

class Grain.Bite [Grain] : Prop where
  le : Grain.p ≤ Room.Two.radius / 100

theorem preGrains_bite : PreGrains (@Grain.Bite) :=
  ⟨_, div_pos Room.Two.radius_pos (by norm_num : (0:ℝ) < 100), fun _ h => ⟨h⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
