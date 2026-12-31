module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck

/-!
# The canonical light wave

Lift of the auxiliary linear metric perturbation on the empty
background. See ADS xlocal and the launch construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open Ultra Years Launch

def linLight [Dial] [Motives] [UIdx] (a : Axle) : ESU → Phase :=
  Skin.polar.lin Skin.polar.bg (light a)

/-- Region for linLight properties. -/
def lightSlab [Request] [Design] [Moment] : Set ESU :=
  {p | p ∈ ESU.half ∧ |p.1| ≤ 30 * r0}

/-- Regularity, estimates and free equations of linLight. -/
class LightLift [Request] [Design] [Scene] [Dial] [Motives] : Prop where
  smooth : Ev (∀ a, ∀ p ∈ lightSlab, ∀ᶠ q in 𝓝 p, CmAt ESU ∞ (linLight a) q)
  linear : Ev (∀ p ∈ lightSlab, IsLinearMap ℝ (fun a => linLight a p))
  variation : Ev (∀ a, ∃ path, ∀ p ∈ lightSlab, Variation 0 path (linLight a) p 0)
  price (w : List (Fin 4)) (a : Hy Axle) {p : Hy ESU} :
    Ev (p ∈ lightSlab) → ‖Ederivs w (linLight a) p‖ ≲[b0] ‖a‖

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
