module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Low
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Persistence of the radial condition

For closed diamond coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

public section
noncomputable section

open Cartan Set Filter
open scoped Topology Matrix.Norms.Elementwise

class AxisStarAPI : Prop where
  /-- Strengthening of `Pole.persists`. -/
  persists {c K v u R} (cap : PastShape c K v) (star : AxisStar R c K v)
    (frame : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, FrameAt c u q)
    {U : Set (V 4)} (hU : U ∈ 𝓝ˢ K) :
    ∃ δ > 0, ∀ (c' : Cap) (u' : V 4 → FrameData),
      (∀ p ∈ U, p 0 = 0 → c'.Ω p = c.Ω p) →
      (∀ p ∈ U, 0 ≤ p 0 → ∀ᶠ q in 𝓝 p, FrameAt c' u' q) →
      (∀ p ∈ U, 0 ≤ p 0 → dist (u' p) (u p) < δ) →
      ∃ K' v', PastShape c' K' v' ∧ AxisStar R c' K' v' ∧ K' ⊆ U ∧
        ∀ p : V 4, p 0 = 0 → (p ∈ K' ↔ p ∈ K)
  /-- Persistence for ordinary smooth convergence and upper convergence
  of the compacta. -/
  strong {c K v R} (cap : PastShape c K v) (star : AxisStar R c K v)
    (slice : Sliced (c.g v))
    {ι : Type} {l : Filter ι} {f : ι → Cap} {L : ι → Set (V 4)} {w : ι → V 4}
    (tight : ∀ U ∈ 𝓝ˢ K, ∀ᶠ i in l, L i ⊆ U)
    (caps : ∀ᶠ i in l, PastShape (f i) (L i) (w i))
    (metric : ∀ p ∈ K, TendsCAt 2 l (fun i => (f i).g) c.g p)
    (scale : ∀ p ∈ K, TendsCAt 2 l (fun i => (f i).Ω) c.Ω p) :
    ∀ᶠ i in l, AxisStar R (f i) (L i) (w i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
