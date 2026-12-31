module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSch

/-! # Stationary blocks -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Block

/-- Stationary face. -/
def face (a : V 3) (m : ℝ) : Face where
  mass := mass a m
  third := 0
  psi := 0

abbrev faceRest (m : ℝ) : Face := face 0 m

variable {P : Type}

/-- Cue for a quiet interval. -/
abbrev cue (a : V 3) (T : ℝ) : Cue P := Cue.const T (shift a)

/-- Stationary cell, constant top. -/
def cell (a : V 3) (m : P → ℝ) (W : ℝ) : Cell P where
  top _ := W
  u p := state a (m p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch
