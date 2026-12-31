module

-- Also re-export climate success; clients often use it together with installation.
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillEquipment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Drive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.InteriorInstall -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.DeckAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Installed tapes

Description for propagation. `Installed` in `Equipment`,
tape data. Exterior proof in `X.Drive`; interior in `InteriorInstall`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

open scoped Tactic.Generic

theorem installed : Usually (∀ R, Installed R) := /-impl-/ by
  generic e =>
    have : Dressing.Underway := demand% Dressing.underway
    have : Ladder := demand% ladder
    have i := demand% interior_install
    intro R
    cases R
    · exact i.1
    · exact Dressing.install_x .inner
    · exact Dressing.install_x .outer

/-- Interior host comparison on the uncut part of the wedge (not
restricted to points seen by a tape, unlike `Installed.host`). -/
theorem host_i : Usually
    ((View.of K uncut).Null (Region.interior.host - gHost)) := /-impl-/
  interior_install.mono (fun i => i.2)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
