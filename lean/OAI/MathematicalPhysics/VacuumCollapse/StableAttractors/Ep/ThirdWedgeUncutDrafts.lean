module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutFields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeDraft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneMessage
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutPick

-- internal

/-!
# Slow parts of the uncut solution (EUncut)

All fields here composed (aligned), except `gPartOn`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Wedge Cyl ER

variable [Epoch]

/-- The remainder. (Plus the message's cusp, this gives the host on the wedge.) -/
def uRemOn : ℋ (Knob → TenF) := /-impl-/
  fun k => (Studio.draft k).rem

/-- A designated regular part of the remainder.

We need an actual representative, since e.g. clipping can depend on this
choice; hence we name it here once and for all. -/
def uPartOn : ℋ (Knob → TenF) := /-impl-/
  fun k => (Studio.chosen k).2

/-- All slow variables (of the selected uncut solution). -/
@[expose] def uDraftOn : ℋ (Knob → Draft) :=
  fun k => ((uframeOn k, uRemOn k), msgOn k)

/-- The designated regular part in Eulerian coordinates. -/
@[expose] def gPartOn : ℋ (Knob → TenF) :=
  fun k => uPartOn k ∘ chartInvOn k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
