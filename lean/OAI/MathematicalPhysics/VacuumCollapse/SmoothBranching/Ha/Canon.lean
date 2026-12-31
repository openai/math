module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPhysical

/-!
# Chamber projections

Apply to each time slice for the canonical representative of a periodic
field on the chamber.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev canonI : (V 3 → E) →ₗ[ℝ] (V 3 → E) :=
  ballStencil.extendPhys (ball 0.133)

abbrev canonE (r : ℝ) : (V 3 → E) →ₗ[ℝ] (V 3 → E) :=
  bandStencil.extendPhys (band r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
