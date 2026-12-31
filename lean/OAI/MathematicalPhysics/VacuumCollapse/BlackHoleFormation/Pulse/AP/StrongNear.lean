module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Local smooth convergence

Our notation follows `TendsCAt`. We use the same tests on a neighborhood
both for the independent variables and any passive parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open Filter
open scoped Topology ContDiff

variable {ι E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth convergence, through order `k`, on a neighborhood of a set. -/
abbrev StrongNear (k : ℕ) (l : Filter ι) (f : ι → E → F) (g : E → F) (D : Set E) : Prop :=
  ∀ x ∈ D, ∀ᶠ y in 𝓝 x, TendsCAt k l f g y

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
