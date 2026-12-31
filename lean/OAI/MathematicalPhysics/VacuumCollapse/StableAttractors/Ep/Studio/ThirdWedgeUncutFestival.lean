module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutGallery
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutReeling
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutCoast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutDay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeReadPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLowAux

/-!
# Assembling epoch hypotheses for the auxiliary estimates

`show_time` extends `Day` to supply a `Show` at every admissible knob,
supporting `Gallery`, `Tour`, `Refresh`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

public section
noncomputable section

open Wedge

private theorem patch_safe : Usually PatchSafe := by
  refine nearby_readPatch.mono ?_
  rintro _ ⟨r, hr, e⟩
  exact ⟨r, hr, e.mono (fun b x m z n =>
    (b _ lv95 x m z n).trans (Set.image_mono Set.sdiff_subset))⟩

theorem show_time :
    Usually (∃ ld : Ladder, @Reeling.Coast _ ld ∧ ∀ k : ℋ Knob, Ev (‖k‖ ≤ 1) → Show k) := by
  refine (today.and ((stationFIR.and patch_safe).and (Reeling.coast.and lowAux))).mono ?_
  rintro _ ⟨⟨o, _, l⟩, ⟨s, p⟩, c, a⟩
  exact ⟨l, @c l, fun _ m => ⟨⟨o, m⟩, s, p, a⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
