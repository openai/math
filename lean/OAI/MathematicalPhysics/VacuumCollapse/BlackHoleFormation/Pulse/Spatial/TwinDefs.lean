module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair

/-!
# Paired jet estimates for spatial infinity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
open SmoothBranching

open SmoothBranching.Ultra

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint weighted Lipschitz estimate at a point. -/
structure Twin (d : Hy ℝ) (k : ℕ) (A : Hy ℝ)
    (f : Hy (Bool → E → F)) (x : Hy E) : Prop where
  left : JetAt .base k A (f false) x
  right : JetAt .base k A (f true) x
  diff : JetAt .base k (A*d) (fun z => f false z - f true z) x

/-- Ordinary-language version without implicit constants. -/
structure TwinLE (d : ℝ) (k : ℕ) (A : ℝ)
    (f : Bool → E → F) (x : E) : Prop where
  cd : ∀ i, ContDiffAt ℝ k (f i) x
  left : jnorm k (f false) x ≤ A
  right : jnorm k (f true) x ≤ A
  diff : jnorm k (fun z => f false z - f true z) x ≤ A*d

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
