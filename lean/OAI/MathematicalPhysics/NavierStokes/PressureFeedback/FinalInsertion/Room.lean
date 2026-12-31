module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Master.PhasesForKStage

/-!
# Symbol room of the K solver

One set of slots and wavelengths. One angular and spatial workspace.
The solver is used with either of two gate schedules, differing
only in the last slot — we can allow extra shifts of the probe
angle there to enforce probe-independence.

Defined in stages:

* `Room`: fixed before knowing wave stocks;
* `Stage`: the slope schedule;
* `Gates`: shifts permitted by the apertures.

For many applications (including very deep launches), only the
static data in `flag` is needed; in particular the static vertical
width differs from the room's rough through-time width.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)

variable [Scale] [p : Params]

section

/-- Workspace, static spatial frequency cap, and core for angular payload. -/
class Room where
  world : World (Fin 19)
  dxStatic : AsymptoticVector3
  core : Set AsymptoticVector3

class Stage where
  reed : Master.Reed

abbrev Ang := Fin 19 → 𝓡
abbrev Gate := Fin 17 → Ang → Set (AsymptoticVector3 × Ang)

/-- Shift apertures of the full ceremony. -/
class Gates where
  main : Gate

/-- Add freedom to shift probe. -/
def solo (g : Gate) : Gate :=
  fun i a => g i a ∪ {_p | i = 16 ∧ ∀ k : Fin 19, k ≠ 18 → a k = 0}

/-- Static data parametrized by gate and slope schedule. Useful e.g.
to define the gates themselves. -/
def banner [Room] (r : Master.Reed) (g : Gate) : Banner (Fin 19) 16 where
  W := Room.world.W
  dx := Room.dxStatic
  da := Room.world.da
  slot := Master.slot
  ell := Master.ell
  theta := r.phase
  grad := r.grad
  core := Room.core
  gate := g

variable [Room] [Stage] [Gates]

/-- Aperture for solver modes. Use `true` to run in the dark: unseeded, admits
low early-time rates. -/
def gate (dark : Bool) : Gate :=
  if dark then solo Gates.main else Gates.main

def flag (dark : Bool) := banner Stage.reed (gate dark)

def score (dark : Bool) := (flag dark).score Room.world 1

end

/-!
## Solver prices

* Very high precision at the first, Q-clock junction. We need
  tight control of the bias even in units appropriate for
  the *next* slot, for correction of root geometry.
* Much lower precision needed at the final junction, where we
  close the solve; we solve even with a relatively large seed.
-/

/-- Sharp log seed scale. Cell units at the final slot. -/
def logSeed := Master.toll 16 - p.B 900 / 2

/-- Multiplier on a normalized fundamental-mode seed. -/
def tau := cpowN logSeed

/-- Larger radius for the through-probe amplitude disc. -/
def slack := cpowN (-(1.1 * p.B 818))

/-- Log fee all slots. For composers' and moment transmission prices
independent of fine priming charges. -/
def cupFee := p.B 812.4

/-- Target service precision at each junction. -/
def target (j : Fin 18) : ℝ :=
  if j = 0 then p.B 830.2
  else if j = 17 then 0.8 * p.B 818
  else (33 - j.val) * p.B 823

def terms : Terms 16 where
  ell := Master.ell
  w := Master.toll
  a := target
  h i := if i = 16 then p.B 818 else target i.castSucc
  p _ := p.B 812.7
  q := p.B 812.7

/-- Engine solve radius. -/
def radius : ℝ := exp (-(2 * Master.toll 1) - p.B 810)

/-- Fee speed for the Q packet adjustment. Only used at slot 1. -/
def fee : ℝ := exp (2 * Master.toll 1 + p.B 809)

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
