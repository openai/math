module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Phase

/-!
# Bridge matching: inverse aiming map

PRS I.B, SB Ra. Aim from a bridge seam `z` at the two endpoint
energy measures, setting residual and section coordinate to zero.
We need a single-valued smooth section near the symmetric atomic arc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff FastInstances FastInstances.Normed Spec.Tempo

namespace Phase

/-- Trajectory from the seam converges to the horizon, and stays
under a coarse potential bound. -/
structure Good (z : Phase) : Prop where
  stable : z.Stable
  pos : 0 < z.q.re
  bound : ∀ t : ℝ, 0 ≤ t → (dyn.flow z t).q.re < 10

def mark (z : Phase) := z.b + 10 * z.N

def aim (z : Phase) : Phase := ((z.E,z.rev.ν),z.mark,z.ν)

def target (m n : Mass) : Phase := ((0,m),0,n)

def dot (h : ℝ) : Mass := (h : ℂ) • atom center

structure Section (U : Set Phase) (s : Phase → Phase) : Prop where
  op : IsOpen U
  arc : ∀ h ∈ Ico 0 1, target (dot h) (dot h) ∈ U
  seam : ∀ x ∈ U, (s x).Good ∧ (s x).rev.Good ∧ (s x).aim = x
  diff : ∀ x ∈ U, DifferentiableAt ℂ s x
  real : ∀ x ∈ U, bar x = x → bar (s x) = s x

end Phase

class Matching : Prop where
  exists_section : ∃ U s, Phase.Section U s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter
