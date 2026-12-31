module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Tame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Field

/-! First-order dependence of auxiliary horizon cuts. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open Kerr SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

def HorizonQuadRegime (D : Set Backdrop) : Prop :=
  ∀ (θ : Quad) (d₀ : Backdrop) (_ : d₀ ∈ D) (d : Hy (Four → Backdrop)),
    Ev (∀ a, d a ∈ D) →
    θ.Tame (OutClose 40) (fun a => (d a).g) →
    θ.Calm Cylinder (fun a => (d a).g) →
    (∀ a, ∃ η : Hy ℝ, η ≺ 1 ∧ Ev (OutClose 40 (d a).g d₀.g η)) →
    ∀ n : V 3, n ≠ 0 →
      θ.SmoothAt 2 (fun a m => (d a).h (0, dir m)) (fun m => d₀.h (0, dir m)) n

class HorizonQuadAPI : Prop where
  regime : ∃ D ∈ general, HorizonQuadRegime D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop
