module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Statement
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Extraction
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Killing
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed.Profile
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed.Visibility
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Optic.Beam

/-!
# Assembly of Theorem B of paper III
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo

set_option autoImplicit false

/-- Existence of echoing vacuum spacetimes with a visible ray. -/
public theorem visibleRay : VisibleRay := by
  intro k _
  obtain ⟨ε, pos, h⟩ := interval k
  refine ⟨ε, pos, fun b hb => ?_⟩
  obtain ⟨S, rfl⟩ := h b hb
  obtain ⟨d, gen, prof, scale⟩ := S.profile
  refine ⟨_, _, _, _, _, _, d, S.vacuumEcho, S.similarity _, S.similarity _, S.disjoint,
    gen, prof, ?_, S.visibility⟩
  rw [S.sheet_metric]
  exact S.optic.beam scale

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo
