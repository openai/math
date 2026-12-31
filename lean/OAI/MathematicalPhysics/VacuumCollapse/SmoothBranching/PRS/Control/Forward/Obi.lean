module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Data

/-!
# Local observers

For panning calculations related to the interaction problem. The
observer can use an arbitrary chart, controlled in particular by
the spatial inverse derivatives. We will use radar charts with
anisotropic zooming.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Ultra Stab.Laser Stab.Laser.Focus WJ Filter
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

structure Stand (W : Scale) (x : Hy X) (r : Hy ℝ) (σ : Hy (X → X)) (φ : Hy (X → ℝ))
    (β : Hy (X → X)) : Prop where
  pos : Ev (0 < r)
  cost : r ≲[W.sub] 1
  normal : W.K⁻¹ ≲[W.sub] r
  center : Ev (σ 0 = x)
  left : Ev (β ∘ σ =ᶠ[𝓝 0] id)
  right : Ev (σ ∘ β =ᶠ[𝓝 x] id)
  smooth : Ev (ContDiffAt ℝ ∞ β x)
  offset : SmoothJetAt W.sub 1 (fun y => σ y - x) 0
  inv : SmoothJetAt W.sub r⁻¹ (grad β ∘ σ) 0
  phase : Ev (ContDiffAt ℝ ∞ φ x)
  slope : SmoothJetAt W.sub 1 (grad φ ∘ σ) 0

/-- Set up a panning observer at `x`, time/space scale ≥ `r`, observing
in the chart `σ` about reference phase `φ`. -/
def Mount (W : Scale) (x : Hy X) (r : Hy ℝ) (σ : Hy (X → X)) (φ : Hy (X → ℝ)) : Prop :=
  ∃ β : Hy (X → X), Stand W x r σ φ β

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
