module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Rule

/-!
# Which licenses for patches

Long-lived patches, or islands, are made in the annular stations; also
allow a seed patch in the private case. We set the license functions of
the checkpointing scheme accordingly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false

public section
noncomputable section

section
open Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [J.Ray.Rule] [T.Ray.Rule]

class Spec [Rules] : Prop where
  vortex : Rules.vortex = T.Ray.Rule.rule
  island : Rules.island = annRule (fun s => s.hall.ann) J.Ray.Rule.lic

@[instance_reducible, expose]
def makeRules : Rules where
  island := annRule (fun s => s.hall.ann) J.Ray.Rule.lic
  vortex := T.Ray.Rule.rule

attribute [local instance] makeRules

theorem specification : Spec := ⟨rfl, rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Plate.makeRules SmoothBranching.ADS.Ext.Plate.specification

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
