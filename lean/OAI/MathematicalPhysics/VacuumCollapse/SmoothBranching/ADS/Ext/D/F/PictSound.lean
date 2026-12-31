module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareTreaty

/-!
# Sync convention

While renewing the field in one emission frame (ADS demit), we require
lines to synchronize with spacetime rotations and respect deck periods.
Cartesian metric and density lines transform alike under these rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom] {τ : Type}

def Frame.cadence (p : Frame) : Cadence :=
  if p.act = .fan then .entered else .refinement

def Frame.beat (p : Frame) := Beat p.cadence p.y.time p.mz

namespace Pict

structure Sync (p : Frame) (f : Line τ) : Prop where
  turn (r a b) : f (key r (still a + b)) = a.turn.pull (f (key r b))
  beat {a} : p.beat a → ∀ r b, f (key r (a+b)) = f (key r b)

end Pict

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
