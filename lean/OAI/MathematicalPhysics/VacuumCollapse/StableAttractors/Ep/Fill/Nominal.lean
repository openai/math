module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.NominalDefs

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity.Finish
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillRawAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketNomClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- end internal

/-!
# Estimates for the filled nominal (EFill)

Entry point for clients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

-- begin internal

namespace Cavity
open scoped Tactic.Generic

/-! Assemble the inputs for filling. `conclude` also used in SlotLink and Lift. -/

theorem conclude {P : [Epoch] → Prop} (main : ∀ [Epoch] [Ladder] [Given], P) : Usually P := by
  generic[20] e =>
    have : Ladder := demand% ladder
    have : cfg.Ready := demand% ready
    have : Env := by
      refine ⟨inferInstance, demand% wedges, demand% patchBase, demand% raw,
        demand% stationFIR, demand% uncutFIR, demand% flatStation_good,
        demand% flatStation_period, demand% station_good, demand% station_cvg,
        demand% rates_good, ?_, ?_⟩
      · have hk := demand% rates_κ
        evt [demand% station_rates] with h
        rwa [h]
      · have h := demand% flatStation_safePatch
        evt [demand% station_inside] with hi
        exact fun x hx => hi x (h.inside x hx).2.1.le
    have : Budget := demand% budget
    have : Given :=
      ⟨demand% clipPatch, demand% nomClip, (demand% uncutBook) tuned (.all tuned_norm)⟩
    exact main

end Cavity

-- end internal

public theorem nominal : Usually Nominal := /-impl-/
  Cavity.conclude Cavity.estimates

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
