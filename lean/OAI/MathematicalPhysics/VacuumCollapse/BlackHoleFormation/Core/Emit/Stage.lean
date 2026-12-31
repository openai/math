module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun

/-!
# Emitter staging after calibration
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open SmoothBranching.Emitter Filter

/-- The base station passes emitter and tide tests. We call the stride here
the *short period* in the emitter construction: large enough for strict
inequalities, but the actual long-period asymptotics can superpose a much
longer period. -/
class Stage [BaseStation] [Stride] : Prop where
  base : ∃ (p : Profile) (s : Station p),
    p.D = World.disk ∧ p.P = Stride.T ∧ s.g = BaseStation.gi ∧
    GoodBasic p s s.g p.ρ ∧ s.θ < p.ρ ∧ s.Curvature true
  tide : Tide

/-- Stride requirements at calibration. -/
class Setup [BaseStation] : Prop where
  stride : ∀ᶠ n in atTop, ∀ [Stride], Stride.reps = n → Stage

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Emit.Stage.tide

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit
