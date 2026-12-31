module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Wave operator terminology

Some low-import definitions. See [V, A5 and E2].
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

/-- Conjugation on a complex Banach space; its fixed points form the
real space. -/
structure Reality (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  conj : E →L⋆[ℂ] E
  invol : Function.Involutive conj

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Power stable, i.e. spectral radius < 1 on a complex Banach space. -/
def IsStable (A : E →L[𝕜] E) : Prop :=
  ∃ n : ℕ, ‖A ^ n‖ < 1

/-- Strong-star convergence of a net of operators, with a uniform local bound. -/
structure StrongStarAt {ι : Type*} (A : ι → E →L[𝕜] F) (l : Filter ι) (B : E →L[𝕜] F) : Prop where
  bound : ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C
  strong : ∀ x, Tendsto (fun i => A i x) l (𝓝 (B x))
  dual : ∀ f : F →L[𝕜] 𝕜, Tendsto (fun i => f.comp (A i)) l (𝓝 (f.comp B))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
