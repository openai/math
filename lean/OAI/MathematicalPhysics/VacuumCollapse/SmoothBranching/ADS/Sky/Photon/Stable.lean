module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena

/-!
# Photon ring stability

Internal criterion for formation, after diagonalization.
See ADS `zphoton`. A causal affine geodesic tending to spatial-clock
future infinity in this ring has infinite affine length.
The conclusion uses no periodicity of the background or exact
high-inclination toric action at diagonal scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Align Filter Set
open scoped Topology

/-- No finite affine interval with constant norm squared nonpositive,
nonzero velocity, image confined to `ring`, and `time` tending to infinity. -/
def NoCapture (g : V 4 → Mat 4 4) (ring : Set (V 4)) (time : V 4 → ℝ) : Prop :=
  ∀ (a b : ℝ) (_ : a < b) (x v : ℝ → V 4) (μ : ℝ) (_ : 0 ≤ μ),
    (∀ t ∈ Ioo a b, x t ∈ ring ∧ v t ≠ 0 ∧
      bil (g (x t)) (v t) (v t) = -μ ∧
      HasDerivAt x (v t) t ∧
      HasDerivAt v (-Coord.christApply g (x t) (v t) (v t)) t) →
    ¬ Tendsto (fun t => time (x t)) (𝓝[<] b) atTop

/-- Stability in macroscopic compact coordinates,
for the reference cap exterior physical metric. The sign is physical future. -/
class StableAPI [Request] [Design] [Scene] [Arenas] : Prop where
  cap : Ev (NoCapture (Canvas.phys 1 arena.cap)
    {x | |rad (sp x) / m - 3| ≤ 0.09}
    (fun x => -x 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon
