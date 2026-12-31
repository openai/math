module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair.XExportDefs
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair.XExportDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.DeckAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

-- internal

/-!
# Finished exterior pair estimate sheet

Produces the X inputs to Climate. At this stage fields are smooth on
the torus. Tension comparison here is between actual field and host,
using bare settings on both sides, through and beyond the horizon.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair

set_option autoImplicit false

open scoped Tactic.Generic

open ER Cyl
open Dressing -- internal

theorem sheet : Usually Sheet := /-impl-/ by
  generic e =>
    have : Underway := demand% underway
    have : Ladder := demand% ladder
    refine ⟨aperture, pilot_ok.emit_ok.done, pilot_full.done, pilot_ok.emit_ok.band,
      mellow_band,
      fun s x => (pilot_full.low s x).lower (by exact_mod_cast cuff_sufficient),
      mellow_compare, emit_compare, fun s => ?_, pilot_ok.emit_overlap⟩
    apply View.bd_of.mpr
    intro y hy
    refine strain_compare (s := s) ?_
    cases s
    · exact docked (hy.mono fun h => h.1) (hy.mono fun h => h.2)
    · exact ⟨hy, by intro k; cases k⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair
