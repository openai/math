module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.ABI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerPof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flint.ControlThroughFlint

/-!
# Pinned tests for a site

Macroscopic solvability criterion used with specific complex multipliers
(circle for gap, real border to witness jump).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open scoped FastInstances FastInstances.Normed

/-- Circuit setting for the specified sibling gains, on one cylinder. -/
def Site.form (s : Site) (d : Bool → ℝ) (side : Bool) : Replay.Form where
  way := s.way
  side := side
  P := Boiler.Pof side s.g s.T
  fund := s.fund side
  wait := s.wait
  dev i := Flint.device (s.width i)
  r := s.width
  h := s.power d

theorem Site.funds (s : Site) (d : Bool → ℝ) (side : Bool) :
    (s.form d side).Funds := fun _ => Site.mem_fund

/-- The hypothesis for a spectral test. -/
structure Loc.Challenge (l : Loc) (toll : Hy ℝ) (d : Hy (Bool → ℝ)) (side : Bool)
    (z : Hy ℂ) (band : Hy Replay.Band) (defect : Hy ℂ) : Prop where
  lower : Ev (Real.exp (toll * l.site.period) ≤ ‖z‖)
  upper : ‖z‖ ≲[Budget.level 1] 1
  replay : Replay.Good l.scale (l.site.form d side) z band defect

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
