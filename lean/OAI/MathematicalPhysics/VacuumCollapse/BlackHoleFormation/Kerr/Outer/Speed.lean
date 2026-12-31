module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs

/-!
# Reading off the metric

The second conclusion gives a convenient quotient of `speedX` by `x`.
This is used near scri, in particular for strict outflow through the
artificial far walls in our a priori estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.CEFE Filter
open scoped Topology ContDiff

def ratio (r : ℝ) (dx : V 4) (g : Mat 4 4) (ℓ : V 4) : ℝ :=
  r - 2 * bil g⁻¹ dx ℓ - r * bil g⁻¹ ℓ ℓ

class ReadAPI : Prop where
  metric {D : Set (V 4)} {u : V 4 → Raw}
    (band : ∀ z ∈ D, x z ∈ Set.Ioo 0 (9/10))
    (near : ∀ z ∈ D, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y ∧ unsplitAt u y 0 = 0 ∧
      (u y).I = Model.I y ∧ (u y).cof.det ≠ 0) :
    VacuumOn ∞ D (Raw.metric ∘ u) ∧
    ∀ z ∈ D, speedX (Raw.metric ∘ u) z =
      x z * ratio (x z) (covX z) (u z).metric (fun i => ((u z).A i).lam)
  model_speed {p z : V 4} (hp : ‖p‖ < 1/100) (hz : x z ∈ Model.band) :
    speedX (Model.g p) z = x z * ratio (x z) (covX z) (Model.g p z)
      (fun i => ((Model.raw p z).A i).lam)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer
