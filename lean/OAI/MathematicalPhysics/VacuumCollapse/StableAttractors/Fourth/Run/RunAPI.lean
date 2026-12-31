module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RunSort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunRecur -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Splice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.SeamAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunStep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroAdmit

/-!
# Propagation through many crossings (ERun)

Our variant works directly with phase-space tiles, not spatial state functions, at seams;
uses globally scaled blocks to handle switches and off-diagonal costs;
gives per-term estimates; and launches from individual specified start atoms.

Given parameters including a good clock (`Macro.Clock`), use `run` to get
an internal family of solutions for all valid path inputs (`Run.Trace`).
See `Input.Valid`, `Solution.Good`, and `Runs` (`Run.Spec`) for the guarantees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

theorem run : Usually (
    ∀ (R : Region) (k : Shape) (c : Clock) (C : ℋ (Coupler k)) (x : ℝ),
      c.Good R → Coupler.Good R C → R.base ≤ x →
        Runs c (stepReach c R) R C x) := /-impl-/ by
  generic e =>
    intro R k c C x hc hC hx
    obtain ⟨B, hB⟩ := (demand% seam) R k c C x hc hC
    have hl := (demand% Splice.splice) R k c C x hc hC hx B hB
    have hs := (demand% sorting) R c x hc
    obtain ⟨w, hw⟩ := glue hs hl
    exact ⟨B.toBook, hB.works, (demand% stepping) hc hx hw⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
