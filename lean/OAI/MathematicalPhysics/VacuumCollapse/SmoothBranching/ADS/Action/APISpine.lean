module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBoot

/-!
# The physical history

`Spine`: identifies the classical trajectory `phV` of the bootstrap
with an on-shell, gauged extension of the strip seed. Abstractions also
used in the construction through intermediate times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section

noncomputable section

open RM Ultra Years Set
open scoped FastInstances FastInstances.Normed

/-- Extension of the seed through time `t` in the retarded gauge. -/
structure BoundSpine [Primitive] [Request] [Design] [Moment] [StagePt]
    (t : ℝ) (f seed : ESU → Phase) : Prop extends Book (Strip.time (-1)) t f where
  gauged : Gauged t f
  agrees : EqOn f seed (iSlab (Iic (Strip.time 6)))

variable [Dial] [Fleet] [Vessel]

section
variable [StagePt] [Voyage] [UIdx]

def actualAt (w : Control) (p : ESU) : Phase :=
  pump p + (phVAt w p).vals

def actual [Aim] : ESU → Phase := actualAt control

end

variable [Primitive] [Request] [Design] [Scene] [Pace] [Stage] [Strip.Seed]

class Spine : Prop where
  written [Voyage] :
    Ev (∀ w ∈ wet, letI := leg w
      phVAt w = paper (actualAt w) ∧
        BoundSpine (tT + 2 * L) (actualAt w) (Strip.seed w))

theorem spine_actual [Spine] [Voyage] [Shot] [Span] [GoodShot] [Afloat] :
    Ev (phV = paper actual ∧ BoundSpine (tT + 2 * L) actual (Strip.seed control)) := by
  filter_upwards [Spine.written, wet_control, GoodShot.course] with i h hw hc
  specialize h control hw
  rw [hc.leg_eq] at h
  exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
