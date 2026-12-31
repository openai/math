module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchFoundry

/-!
# Putting together the passes of the exterior iteration

AdS chapter G. Combine:

* launch (`Foundry.Prepared`);
* advance (one-step improvement, over the secondary zoom);
* the iteration principle, taking real steps to obtain
  an exact exterior to the given model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry

set_option autoImplicit false

@[expose] public section
noncomputable section

section

variable [Request] [Design] [Block] [Foundry]

class Advance : Prop where
  step : Established model (fun s => s.Advance)

class Final : Prop where
  exact_solution : model.Final

theorem makeFinal [ArchiveTheory] [OK] [Prepared] [Advance] : Final :=
  ⟨ArchiveTheory.iterate model OK.good Prepared.prepared Advance.step⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Foundry.makeFinal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry
