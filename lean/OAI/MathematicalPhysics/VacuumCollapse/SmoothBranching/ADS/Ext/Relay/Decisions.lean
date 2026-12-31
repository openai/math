module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastChorus

/-!
# Decisions for the relay

Choosing data for the relay construction. Here begins an
assembly point; see also `Card` (inputs), `Low` (assembling a
layer), `Chorus` (assembling staves), `Server` (margin
selection).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Decisions

set_option autoImplicit false

public section
noncomputable section

section
variable [Request] [Design] [Forecast]

/-- The relay needs no further restriction on the aperture cone. -/
@[instance_reducible, expose] def stop [Block] : EtaStop where
  ceiling := 1
  pos := one_pos

section

variable [PiecerAll]

@[instance_reducible, expose] def press [Block] : Press := codedPress
@[instance_reducible, expose] def head [Block] : Head := codedHead

attribute [local instance] press head
theorem harmony [Block] : @Harmony _ _ _ _ press head := ⟨rfl, rfl⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Decisions.stop
  SmoothBranching.ADS.Ext.Relay.Decisions.press
  SmoothBranching.ADS.Ext.Relay.Decisions.head
  SmoothBranching.ADS.Ext.Relay.Decisions.harmony

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Decisions
