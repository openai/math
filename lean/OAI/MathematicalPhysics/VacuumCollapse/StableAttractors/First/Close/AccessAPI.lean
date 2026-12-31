module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Access
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Body -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Dyad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Track

-- internal

/-!
# Domain and openness API for selection

Deterministic entry points needed for statistical selection.

* `admits` validates our choice of inlet domains (`trays`). Uses
  compactness in `Body` and dyadic estimates in `Dyad`.
* Properties from `Access`, in particular the openness and polynomiality
  facts used to get estimates simultaneously on the whole input family; from `Track`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped EvRW

attribute [local instance] Run.curr

variable [Cut] [Run]

theorem admits : Admits (fun u => (wheel u).g) trays := /-impl-/ by
  constructor
  · exact desk.mono fun h => h.trays_small.compact
  · exact desk.mono fun h => h.trays_small.metrizable
  · exact fun _ => Set.mem_insert _ _
  · intro u p hu hp
    have hex : Ev (∃ x ∈ broad u, feed u x = p) := hp.mono fun h => by
      rwa [trays_eq] at h
    obtain ⟨x, hx⟩ := Ev.exists_iff.mp hex
    obtain ⟨hx, he⟩ := Ev.and_iff.mp hx
    evrw [← he]
    exact Here.feed_ok hu hx

theorem access : Ev Access := /-impl-/
  access_impl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
