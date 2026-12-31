module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Tame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Field

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Kerr SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-- Passing secant control to the projected jets for optics. Use the
order-six error estimates on the open cylinder; only pointwise
vanishing of secant defects is needed there. -/
def ScriQuadRegime (D : Set Backdrop) : Prop :=
  ∀ {θ : Quad} {d : Hy (Four → Backdrop)} {d₀ : Backdrop},
    d₀ ∈ D →
    Ev (∀ a, d a ∈ D) →
    θ.Tame (OutClose 6) (fun a => (d a).g) →
    θ.Calm Cylinder (fun a => (d a).g) →
    (∀ a, ∃ η : Hy ℝ, η ≺ 1 ∧ Ev (OutClose 6 (d a).g d₀.g η)) →
    ∀ p, Scri.OK 100 p → Scri.projects 100 p ∈ d₀.cyl.dom →
      θ.SmoothAt 5 (fun a => Scri.gw (d a).cyl.g ∘ Scri.projects 100)
        (Scri.gw d₀.cyl.g ∘ Scri.projects 100) p

class ScriQuadAPI : Prop where
  regime : ∃ D ∈ general, ScriQuadRegime D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop
