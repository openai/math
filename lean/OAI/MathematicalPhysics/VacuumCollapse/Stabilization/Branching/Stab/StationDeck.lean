module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Outputs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Running a recipe

Data shapes for the station tuning theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option genSizeOf false
noncomputable section

open SmoothBranching

section

structure Shot (θ : Turf) (n : ℕ) (B : Finset Meter) extends Console θ where
  delta : V n
  z : Volts B
  deriving Inhabited

variable {θ : Turf} {n : ℕ} {B : Finset Meter}

def Shot.read (t : Shot θ n B) : Volts B := fun i => t.outputs i

/-- Parameters of a shot; includes use of the recipe. -/
structure Shot.Cast (t : Shot θ n B) (s : Console θ) (x : Feed) : Prop where
  period : t.P = s.P
  cut : t.cut = s.cut
  damp : t.damp = s.damp
  cap : t.cap = s.cap
  job : t.cmd.job = s.cmd.job
  kit : t.cmd.kit = s.cmd.kit
  device : t.cmd.device = s.cmd.device
  board : t.board = B
  scene : t.scene = x.west.shrink
  east : t.east = x.east
  k : t.k = x.k
  rates : t.rates = x.rates
  slip : t.cmd.slip = x.slip
  tilt : t.cmd.tilt = x.tilt
  tape : t.tape = (x.recipe.play t.z t.delta).1
  xi : t.xi = (x.recipe.blend t.z).2.1
  knobs : t.cmd.knobs = (x.recipe.blend t.z).2.2
  zero : ∀ i ∈ t.cmd.job.c.nodes, t.detune i = 0

structure Deck (θ : Turf) (n : ℕ) (B : Finset Meter) where
  raw : Feed → Volts B → Shot θ n B
  solve : Feed → Volts B → Volts B
  deriving Inhabited

/-- Run a station with prescribed outputs. -/
def Deck.play (d : Deck θ n B) (x : Feed) (y : Volts B) : Shot θ n B :=
  d.raw x (d.solve x y)

/-- Shift a recipe in tape direction. -/
def Recipe.shift (c : Recipe) (p : Page) : Recipe :=
  { c with seed := (c.seed.1 + p, c.seed.2) }

@[simp] lemma Recipe.shift_zero (c : Recipe) : c.shift 0 = c := by simp [Recipe.shift]

abbrev Plant (θ : Turf) := Run θ → Cmd → Cal.Site

/-- Base console, center recipe, and solver for nearby feeds.
`r` counts auxiliary pins: `r = 0` means only physical detunings are
constrained along with the output board.
`plant` attaches the sites. -/
structure Desk (θ : Turf) where
  base : Console θ
  n : ℕ
  r : ℕ
  recipe : Recipe
  plant : Plant θ
  deck : Deck θ n base.board
  deriving Inhabited

end

variable {θ : Turf}

abbrev Desk.B (d : Desk θ) := d.base.board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
