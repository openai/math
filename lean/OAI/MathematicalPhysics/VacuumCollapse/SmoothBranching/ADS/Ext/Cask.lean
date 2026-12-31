module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
import Mathlib.Tactic.ScopedNS

/-!
# Metric on the core annulus

Minimal data interface to the final glued geometry of the chamber
in compact coordinates (BL type), so that we can state e.g. optical
properties both before and after diagonalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra

class Cask [Request] [Design] [Scene] where
  /-- Physical metric in core units. Coordinates are Cartesian, time
  future in the exterior construction. -/
  g : Hy (V 4 → Mat 4 4)

@[instance_reducible]
def Cask.diag [Request] [Design] [Blocks] [Diag] [∀ [Track], Cask] : Cask :=
  ⟨takeDiag Cask.g⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Cask.diag

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
