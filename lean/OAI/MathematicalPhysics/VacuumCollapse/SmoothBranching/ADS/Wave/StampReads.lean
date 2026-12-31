module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Stamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Puffer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs

/-!
# Reading the pump

Before diagonalization. Includes a band through the wall, and derivatives
of moderate growth to every fixed order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section

open Ultra ZoomCalc
open scoped Matrix.Norms.Elementwise

variable [Request] [Design] [Block]

def Stamp.band : Set (KV 4) :=
  {x | krad (space x) ≤ 1 ∨ High (c 156) (krad (space x) - 1)}

class StampReads [Stamp] [Puffer] : Prop where
  regular : RegularZ (c 156) Stamp.g Stamp.band
  models : ModelsOn Stamp.g Puffer.g Stamp.band
  tame : TameZ Puffer.g Stamp.band
  d0 : Reads Stamp.d0 Puffer.d0
  omega : Reads Stamp.ω Puffer.ω
  d0_high : High 0 Stamp.d0
  omega_high : High 0 Stamp.ω

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
