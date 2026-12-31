module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSystem
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveUniform
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnSmooth

/-! # The AP state spin action -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

public section

lemma State.turn_real_eq {r : ℝ} (hr : r ≠ 0) (s : State) : s.turn r = s := by
  suffices s.turn r = s.turn 1 by simpa using this
  unfold turn Conn.turn AP.turn
  rw [rot_ofReal hr, rot_one]

lemma State.spinAction : SpinAction State.turnL where
  mul c d _ _ := State.turn_mul c d
  radial _ hr := State.turn_real_eq hr.ne'
  cd _ := State.contDiffAt_turnL

lemma isEquiv_iff_covaries {s : Pt → State} :
    IsEquiv s ↔ Covaries State.turnL s := Iff.rfl

lemma IsEquiv.radialSpin {s : Pt → State} (h : IsEquiv s) : RadialSpin s :=
  fun p hp r hr => (h p hp _ (by exact_mod_cast hr.ne')).trans (State.turn_real_eq hr.ne' _)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
