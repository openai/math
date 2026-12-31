module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationConsole
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.TapeImage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Tuning outputs

The detunings, and the remaining outputs: allocator, pin and optical rows.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open SmoothBranching

variable {θ : Turf}

namespace Run

variable (s : Run θ) (c : Cmd)

def detune : Code.Node → ℝ := c.detune s.I

def outputs : Meter → ℝ
  | .row r => c.row s.I r
  | .alloc i => (s.east.expand s.xi).output s.v i.1 i.2
  | .pin i => c.device.val s.E c.knobs i

/-- Differential of the outer array. Tilt and slip fixed. -/
def doutputs (du dv : Ground (EAlg.Ten ℝ)) (dxi : Ha.Slots ℝ) (dk : Hb.Knob → ℝ) : Meter → ℝ
  | .row r => c.drow s.I (s.dI du) dk r
  | .alloc i => (s.east.expand dxi).output dv i.1 i.2
  | .pin i => c.device.dval s.E c.knobs (s.dE dv) dk i

end Run

namespace Console

variable (s : Console θ)

def detune : Code.Node → ℝ := s.toRun.detune s.cmd
def outputs : Meter → ℝ := s.toRun.outputs s.cmd
def doutputs : Ground (EAlg.Ten ℝ) → Ground (EAlg.Ten ℝ) →
    Ha.Slots ℝ → (Hb.Knob → ℝ) → Meter → ℝ := s.toRun.doutputs s.cmd

end Console

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
