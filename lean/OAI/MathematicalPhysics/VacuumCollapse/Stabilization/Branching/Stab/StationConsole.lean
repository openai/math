module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Command
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Recipe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Show
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Stations with controls
-/

@[expose] public section

set_option autoImplicit false
set_option genSizeOf false
noncomputable section

open SmoothBranching

variable {θ : Turf}

def Run.board (s : Run θ) (c : Cmd) : Finset Meter :=
  Stab.board c.job (s.east.cells s.P) c.device.rows

def Run.input (s : Run θ) (c : Cmd) : Entry :=
  (s.tape, s.xi, c.knobs)

structure Console (θ : Turf) extends Show θ where
  cmd : Cmd
  deriving Inhabited

namespace Console

variable (s : Console θ)

def board : Finset Meter := s.toRun.board s.cmd

def input : Entry := s.toRun.input s.cmd

/-- Solver inputs at the center; used when `c.seed = s.input`. -/
def center (c : Recipe) : Feed where
  west := s.scene.setup
  east := s.east
  rates := s.rates
  k := s.k
  slip := s.cmd.slip
  tilt := s.cmd.tilt
  recipe := c

end Console

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
