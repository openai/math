module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineHubFloor

/-!
# Sleeving on packet data

Connect the amplitude family used for optics to the regular metric
operator on packet data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Screen Lab Echo

variable [Request] [Design] [Block] [Loom] [OptNorm] [Tidy]

def Boat.fabric (v : Boat) : WStable.Fabric where
  α := amp
  σ := v.speed
  x := v.wave
  g a := v.regAt a (.base v.grid)

namespace WStable

class KeelTheory : Prop where
  good {v : Boat} {b : Tray} {p : ℝ} (h : v.Port b false p) :
    v.fabric.Good
  speed (v : Boat) : v.fabric.speed = v.actual
  metric (v : Boat) : v.fabric.metric = v.reg

end WStable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
