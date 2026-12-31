module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Witness in disk coordinates

Interior Weyl identification used for the free mode normalization
and the launch construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Geo Ext.EE
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

class Witness : Prop where
  disk {x v r} (hp : Skin.disk.Pencil bg v r x)
      (hz : 0 < defZ x) (hr : r 0 x = 0) (hr' : HasDerivAt (fun t => r t x) 0 0)
      {E B} (hw : Spot.linWeyl bg v x = defZ x • WCart.disk x (WCart.pack E B)) :
    (Skin.disk.lin bg v (Skin.disk.showP x)).F = packEye E B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
