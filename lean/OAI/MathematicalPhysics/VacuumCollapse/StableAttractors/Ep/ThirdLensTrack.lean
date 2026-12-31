module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensTrackDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensAround -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

-- internal

/-! Duct tracking theorem. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section

open scoped EvRW

/-- Whole-track shadowing by nominal rays. -/
theorem ductTracks : Usually DuctTracks := /-impl-/ by
  apply Lens.built_all.mono
  intro e h
  constructor
  intro p i hp
  have d := h p hp i
  refine ⟨d.stop_free, d.stop_wire, ?_, fun hx => (d.road hx).free,
    fun hx => (d.road hx).wire, fun hx => (d.road hx).tail⟩
  intro x hx m
  evrw [d.start] at m
  exact (d.road hx).launch m

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
