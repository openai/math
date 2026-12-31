module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Course
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Song

/-!
# Kicking range (Cd)

Given a course, obtain an open cap supplying volleys on the actual
trajectory (in the chamber metric), privately with respect to any
requirement covered by the course.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

set_option autoImplicit false
@[expose] public section
noncomputable section

open Stab

class RangeAPI [Tracks] [Stadium] : Prop where
  volley {u : Arena} {p : Page} {c : Course} :
    u.Good → u.Has p → c.Good u.env (u.star p).site u.gallery →
    ∃ t U, c.Cap (u.star p).site u.gallery t U ∧
      ∀ b : Backdrop, (∀ S, c.Rest u.env (u.star p).site S → b S) →
        SkyVolley u p b ⟨(u.star p).I, c.A, c.B, c.z, t⟩ U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick
