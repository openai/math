module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Surface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstBlaze -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstCoal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.HarnessAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Winding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutMatchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeReadPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeMooringAPI

-- internal

/-!
# Supply the premises for Canvas

We collect prior results (especially on the beams) late in the import DAG,
so more of the build can run in parallel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

open scoped Tactic.Generic
open ER Wedge Packet Filter Topology Function
open ER.Inp
open scoped Accelerate

-- begin internal

private lemma degree (P : ℕ → Prop) (h : ∃ n, P n) :
    Usually (∃ n, P n ∧ (n : ℝ) < Epoch.big 1000) := by
  obtain ⟨n, hn⟩ := h
  have := Early.const 1000 (n : ℝ)
  exact this.lt_big.mono fun h => ⟨n, hn, h⟩

-- end internal

public theorem Basis.usually : Usually Basis := /-impl-/ by
  generic[23] e =>
    exact ⟨demand% tack, demand% Winding.winder, demand% uncutBook, demand% tapeBook,
      demand% wedges, demand% nearby_readPatch, demand% rates_good, demand% rates_κ,
      demand% roster, demand% shelf, demand% lanes, demand% kiln, demand% blaze,
      demand% getSupplyKit, demand% recomposer, demand% stationFIR, demand% slowLinCTail,
      fun h => (demand% reel_traces) h, (demand% moored).bounds,
      demand% degree _ (vreg_localF.taylor (E := Track)),
      demand% degree _ (vreg_localF.fderiv.taylor (E := Track)),
      demand% degree _ (vreg_localF.taylor (E := Ramp)),
      demand% degree _ (vreg_localC.taylor (E := Ramp))⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
