module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Strip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed.RepairClosed

/-!
# Closed case: exterior, and the local record after passage repair

The finite-order construction over the closed separating face.
`ReadyA` supplements `Ready` with the upper strip and
chamber-E placement after repair. `SolvedA` puts these hypotheses together
with facts coming from the actual passage repair, in a form that doesn't
need asymptotic hypotheses in launch space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace World.Workspace

/-- Closed-case inputs from the exterior assembly.
`rp` is the repaired E array. Matching is only required pointwise.
The workspace includes the closed-pre chamber in its physical region.
Smooth physical regularity is available wherever the repaired germ is smooth.
-/
structure ReadyA (w : Workspace) (r : ℕ) (d : Data) (gi rp : V 4 → Mat 4 4)
    (G : Graph.Horizon) (F : Sky w.N) (s : Strip w.N) : Prop extends
    w.Ready ((r : ℕ∞ω) + 1) d gi F where
  strip : w.IsStrip G.toRadGraph F s
  e_match : BoxMatch w.g w.ec w.ann rp
  e_full : ∀ ⦃p⦄, p ∈ eCoords → G.gap p ≤ 0 → p ∈ w.ann ∧ w.ec.symm p ∈ w.P
  e_smooth : ∀ ⦃x⦄, x ∈ w.E → (∀ᶠ q in 𝓝 (w.ec x), ContDiffAt ℝ ∞ rp q) → w.Smooth x

/-- Useful properties after combining passage analysis and exterior placement. -/
structure SolvedA (w : Workspace) (r : ℕ) (d : Data) (gi ge rp : V 4 → Mat 4 4)
    (G : Graph.Horizon) (F : Sky w.N) (s : Strip w.N) : Prop extends
    w.ReadyA r d gi rp G F s where
  hr : 2 ≤ r
  basic : G.Basic ((r : ℕ∞ω) + 1) (Iic 0)
  null : G.Null rp (Iic 0)
  graph : G.Smooth (Iic 0)
  reg_rp : ∀ p : V 4, p 0 ≤ 0 → G.gap p = 0 →
    ContDiffAt ℝ 1 rp p ∧ ∀ᶠ q in 𝓝 p, Sliced (rp q)
  null_ge : G.Null ge (Iic 0)
  reg_ge : ∀ p : V 4, p 0 ≤ 0 →
    ContDiffAt ℝ 1 ge p ∧ ∀ᶠ q in 𝓝 p, Sliced (ge q)
  brief : G.BriefPast ge (Iic 0)
  agrees : ∀ ⦃p⦄, p ∈ eCoords → G.gap p ≤ 0 → rp p = ge p
  smooth : ∀ ⦃x⦄, x ∈ w.E → G.gap (w.ec x) ≤ 0 →
    (G.gap (w.ec x) = 0 → G.mark (w.ec x) ≠ G.star) → w.Smooth x

end World.Workspace

class Strips [Worlds] where
  s : ∀ n, World.Strip (Worlds.w n).N

/-- Exterior placement, closed case. -/
class OutdoorA [Run] [Chambers] [Closed.Passage] [Worlds] [Skies] [Strips] : Prop where
  ready : ∀ᶠ n in atTop,
    (Worlds.w n).ReadyA Run.r (Run.d n) (Chambers.gi n) (Closed.Passage.repaired n)
      (Closed.Passage.h n) (Skies.sky n) (Strips.s n)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
