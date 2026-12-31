module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationConsole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.TapeImage

/-!
# Tuning outputs

The detunings, and the remaining outputs: allocator, pin and optical rows.
Only outputs on the meter board need meaning (no pin in unpinned mode).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section

variable {θ : Turf}

namespace Run
variable (s : Run θ) (c : Cmd)

def detune : Code.Node → ℝ := c.detune s.I

def outputs : Meter → ℝ
  | .row r => c.row s.I r
  | .alloc i => (s.east.expand s.xi).output s.v i.1 i.2
  | .pin => c.device.scale s.E s.P

/-- Differential of the outer array. Tilt and slip fixed. -/
def doutputs (du dv : Ground (EAlg.Ten ℝ)) (dxi : Ha.Slots ℝ) (dk : Hb.Knob → ℝ) : Meter → ℝ
  | .row r => c.drow s.I (s.dI du) dk r
  | .alloc i => (s.east.expand dxi).output dv i.1 i.2
  | .pin => deriv (fun t : ℝ => c.device.scale (s.E + t • s.dE dv) s.P) 0
end Run

namespace Console
variable (s : Console θ)

def detune : Code.Node → ℝ := s.toRun.detune s.cmd
def outputs : Meter → ℝ := s.toRun.outputs s.cmd
def doutputs : Ground (EAlg.Ten ℝ) → Ground (EAlg.Ten ℝ) →
    Ha.Slots ℝ → (Hb.Knob → ℝ) → Meter → ℝ := s.toRun.doutputs s.cmd

end Console

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
