module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.API

/-!
# The path for the infinite rectangle

Interface to the construction of disks and eventually the independence
corollary. Compare PRS IV (infinite-rank path with the regularization),
VI.B.1, VI.C–D. This version:

* Uses continuous arcs, not a claim of uniform estimates along the
  whole infinite path.
* Each leg preserves emission capability (with a moving rate), and
  has a rank increase available at the end, in **both** chambers.
* No need to maintain a prescribed growth of the ranks, a simple
  multiplier description, or a horizon along the whole path.
* Heights of regularity and control nondecreasing to infinity.
* Periods fixed per arc; matching of metric and damping at a junction
  is actual equality, including when the period changes. The rank
  increase itself is taken with period unchanged.
* Carries the needed core-swap capabilities directly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Filter Rect
open scoped Topology unitInterval

/-- Swappable arc of vacuum stations (loss `L` for the swap,
height `H`, period `p` dyadic ticks). -/
structure SpinalArc (L H p : ℕ) (g : I → Fabric) : Prop where
  pos : 0 < p
  sound (t : I) : Sound H (g t) X
  echo (t : I) : Echo p (g t)
  cont (t : I) : TendsCOn H (𝓝 t) g (g t) X
  stops : Stops L H p g

/-- Arc ready for emission throughout; lower the rate at the end. -/
def SpinalLeg (L H : ℕ) (a b : Lantern) : Prop :=
  ∃ p : ℕ, ∃ w : I → Lantern,
    w 0 = a ∧ (w 1).tune b.rate = b ∧
    Lantern.Motion H w ∧ (∀ t, Light H p (w t)) ∧
    Rise H p (w 1) b.rate ∧
    SpinalArc L H p (fun t => (w t).g)

/-- Prelude from a prescribed metric. Then an infinite chain of legs,
with resolution capability and local witnesses (balls with no nonzero
Killing field) at the nodes. -/
structure Spine (L k : ℕ) (deck : Fabric) where
  H : ℕ → ℕ
  node : ℕ → Lantern
  large (n : ℕ) : k ≤ H n
  mono : Monotone H
  tends : Tendsto H atTop atTop
  start : ∃ p, ∃ g : I → Fabric, g 0 = deck ∧ g 1 = (node 0).g ∧ SpinalArc L k p g
  step (n : ℕ) : SpinalLeg L (H n) (node n) (node (n + 1))
  fills (n : ℕ) : Fills L (H n) (node n).g
  witness (n : ℕ) : Outward.Exact.Bog.SeamWitness (node n).g

/-- Availability with large starting heights and fixed loss.
Starts at an anchor (for the exterior construction). -/
class SpineAPI : Prop where
  spines : ∃ L, ∀ᶠ k in atTop, ∃ deck : Fabric, G.Anchor (Cyl.met deck) ∧ Nonempty (Spine L k deck)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
