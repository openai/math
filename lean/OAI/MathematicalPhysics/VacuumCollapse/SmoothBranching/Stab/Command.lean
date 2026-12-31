module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics

/-!
# Tuning controls

Everything to specify the optical and pin outputs as functions of the
metrics (Hb6, Hc7).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false
noncomputable section

@[ext] structure Cmd where
  job : Hb.Job
  kit : Hb.MarkKit
  device : Pin.Device
  knobs : Hb.Knob → ℝ
  slip : Code.Node → ℝ
  tilt : Hb.TiltKey → ℝ

instance : Inhabited Cmd := ⟨⟨default, default, ⟨0, 0, 0⟩, 0, 0, 0⟩⟩

namespace Cmd

variable (c : Cmd)

def rack : Gear.Rack := ⟨c.job.c.nodes, c.kit.setting⟩

def row (g : Bichar.Met) : Hb.Row → ℝ := c.kit.eval c.job g c.knobs c.slip c.tilt

def drow (g h : Bichar.Met) (dk : Hb.Knob → ℝ) (r : Hb.Row) : ℝ :=
  deriv (fun t : ℝ => c.kit.eval c.job (g + t • h) (c.knobs + t • dk) c.slip c.tilt r) 0

def opening : Code.Node → ℝ := Hb.opening c.knobs c.slip

/-- Bridge detuning residuals. -/
def detune (g : Bichar.Met) (n : Code.Node) : ℝ :=
  c.kit.detune c.job g n + c.opening n ^ 2

end Cmd

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
