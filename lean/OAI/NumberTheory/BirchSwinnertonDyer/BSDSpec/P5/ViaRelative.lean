module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5.P5
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ViaRelative

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5

open BSD.P4 BSD.P5

/-- Absolute comparison (via relative). -/
theorem absolute_thm_via_relative : Absolute := by
  apply absolute_of_global
  intro K _ _ _ A
  refine ⟨?_,(absolute_comparison_via_rel A).2⟩
  let i : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have h := Endgame.exists_global_relative Basin.chosen A
  rw [← Basin.chosen.δ_bc A i.toRingHom,δ_eq_zero] at h
  simpa using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5
