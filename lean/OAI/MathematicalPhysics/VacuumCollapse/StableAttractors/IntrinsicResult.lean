module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results.IntrinsicStatement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalResult

/-! # Theorem A of Paper V

Now part of our joint `ABC`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section

/-- Stable attractors of vacuum collapse, including intrinsic determination. -/
public theorem paperV_theoremA : Results.PaperV := /-impl-/ by
  filter_upwards [theorems_A_B_C] with M h
  filter_upwards [h] with J h
  obtain ⟨-, x, y, hx, hxy, -, b, -⟩ := h
  refine ⟨x, y, hx, hxy, fun O hsub ho hne => ?_⟩
  obtain ⟨σ, U, hU, hν, -⟩ := b.basins O hsub ho hne
  refine ⟨σ, U, hU.pattern, hν, hU.data, fun d hd => ?_⟩
  have s := hU.spacetimes d hd
  refine ⟨s.exists_mg, fun D h => ?_⟩
  obtain ⟨level, sm, -, P, es, _, collapse, intrinsic, -⟩ := s.conclusion D h
  exact ⟨level, sm, P, es, collapse, intrinsic⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
