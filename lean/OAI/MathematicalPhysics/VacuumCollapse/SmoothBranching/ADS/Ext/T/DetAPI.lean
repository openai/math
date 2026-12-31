module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideLoop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Touch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee

/-!
# Nondegeneracy in the compact pockets

At every step of the compact iteration, both main and private,
we have the determinant tests from `D.E.Touch`. See ADS for the main-lane genericity mechanism.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false

@[expose] public section
section
namespace Det

open D.E.Touch Ultra ZoomCalc Stage Desk Stage.Scenario

class Receipt [Request] [Design] [Forecast] [Block] [Aperture] [Silo.Vista]
    [Battery] [Script] : Prop where
  ready [Zoom] [Desk] [Compact] [Scenario] (i : ℤ) (hi : Ev (0 ≤ here.i + i)) :
    Ready Battery.tests ann hall.lam hall.mz (1000 * Glide.fee (xw i) (menu i))

end Det
end

open scoped BlockGate

variable [Request] [Design] [Glide.Loop]

/-- The finite order chosen in the Newton problem fits in the fine slots. -/
class Permit [Block] : Prop where
  order : Glide.Loop.order < s 210

@[block_gate]
theorem permit : BlockGate Permit :=
  (BlockGate.large (Glide.Loop.order + 1)).mono
    fun h => ⟨h 210 (by decide)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
