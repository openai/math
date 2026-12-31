module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct

-- internal

/-!
Punctured wedge of a valid deck (so in particular whole interior of the wedge)
is in the clear region for kernel probes.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck

set_option autoImplicit false

variable {c : Source.Config} [c.Ready] {s : Station c} {D : Wedge.Drum}

theorem clear_punct (h : s.Deck D) : D.wedge ∩ D.punct ⊆ s.clear := /-impl-/ by
  intro x hx
  exact h.good.mem_clear
    (mem_interior_iff_mem_nhds.mpr (h.sound.tube_nhds hx.1.1))
    (by rw [← h.sound.center]; exact hx.2) (h.temporalAt hx)

theorem clear_wedge (h : s.Deck D) : interior D.wedge ⊆ s.clear := /-impl-/
  fun _ hx => h.clear_punct ⟨interior_subset hx, h.sound.interior_punct_wedge hx⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck
