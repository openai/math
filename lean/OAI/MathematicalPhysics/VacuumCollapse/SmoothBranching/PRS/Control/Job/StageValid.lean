module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasSignal

/-!
# Linear settings

See `Stage.Job`. Conditions at a fixed station and laser gain setting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Job

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra

/-- Legitimate linear job. -/
structure Valid (j : Job) (w : Theater) (d : Hy (Bool → ℝ)) : Prop where
  wide : Optic.Wide w (.reply j) j.f
  support : Ev (∀ b x, j.f b x ≠ 0 → x ∈ zone j.side (if j.pin then 0.120 else 0.130))
  ctrl : ¬j.pin → Ev (‖j.z‖ = 1 ∧ j.band = Replay.Band.blank ∧ j.defect = 0 ∧ j.goal = 0)
  challenge : j.pin → w.Challenge w.anchor.toll d j.side j.z j.band j.defect
  goal : Ev (‖j.goal‖ ≤ 1 ∧ (¬j.band.active → j.goal = 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Job
