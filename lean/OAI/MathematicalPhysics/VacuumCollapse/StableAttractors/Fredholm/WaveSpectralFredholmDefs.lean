module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Fredholm terminology -/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Fredholm of index i. -/
structure Fredholm (A : E →L[𝕜] F) (i : ℤ) : Prop where
  closed : IsClosed (Set.range A)
  finite_ker : FiniteDimensional 𝕜 A.ker
  finite_quot : FiniteDimensional 𝕜 (F ⧸ A.range)
  index : (Module.finrank 𝕜 A.ker : ℤ) - Module.finrank 𝕜 (F ⧸ A.range) = i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
