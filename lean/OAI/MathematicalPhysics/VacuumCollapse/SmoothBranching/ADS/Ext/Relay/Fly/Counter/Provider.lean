module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower.Actual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Paper

/-!
# Proof of the flights interface
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter

set_option autoImplicit false

public section
noncomputable section
section

open ZoomCalc Ultra Geod T.Glide

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap]
variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]
variable [SolveTheory] [Geod.Theory] [J.PlaneTheory] [RenderIntegrationTheory]

@[instance_reducible, expose] def flightProvider : FlightTheory where
  printer := printer
  threshold := (towers 0).choose
  pos := (towers 0).choose_spec.1
  operates := by
    intro _ h dw p m
    obtain ⟨c,rfl,rfl,rfl,_⟩ := (towers 0).choose_spec.2 p m
    exact c.operates
  link := by
    intro _ h dw p r hd hr τ ht m
    obtain ⟨c,rfl,rfl,rfl,_⟩ := (towers 0).choose_spec.2 p m
    exact (c.imprint hd hr ht).row

attribute [local instance] flightProvider

theorem satinProvider : @Satin _ _ _ _ _ _ _ flightProvider where
  polish := by
    intro _ h dw p m
    obtain ⟨c,rfl,rfl,rfl,_⟩ := (towers 0).choose_spec.2 p m
    exact c.polish
  fiberLink := by
    intro _ h dw p r hd hr τ ht m
    obtain ⟨c,rfl,rfl,rfl,_⟩ := (towers 0).choose_spec.2 p m
    exact (c.imprint hd hr ht).fiber

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Counter.flightProvider
  SmoothBranching.ADS.Ext.Relay.Fly.Counter.satinProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter
