module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchTarget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Convergence of launch sequences

Here `ref` is the *reference* datum, of high finite regularity, with static
end. We use a sequence of *seams* of the interior prototype, the would-be-data
for launching (on a disk only; satisfy the constraints only to high accuracy).
Splicing into `ref` and smoothing gives honest data, called the centers.
Each has a neighborhood in the smooth data. We eventually will get the claimed
spacetime for any datum in the neighborhood of one of the centers.

Within appropriately sized neighborhoods, for any choice `Run.d n` of the
datum at index `n` we will have

* Wide convergence to `ref`, captured by `LaunchConvergence` (for exterior propagation);
* accuracy to high order on the disk against the seams (for interior propagation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.Elementwise

class LaunchBase where
  ref : Data

def Launch.order (r : ℕ) : ℕ := r + 11000

class LaunchConvergence [Run] [LaunchBase] : Prop where
  wide : ∀ᶠ n in atTop, Wide (Launch.order Run.r) (Run.d n)
  tends : Tendsto (fun n => wideSq (Launch.order Run.r) (Run.d n - LaunchBase.ref)) atTop (𝓝 0)
  tendsC : ∀ x, TendsCAt (Launch.order Run.r) atTop Run.d LaunchBase.ref x

namespace Launch

/-- A sequence of centers tending to the reference, with fixed tail. -/
structure Centers [Target] [LaunchBase] (c : ℕ → Data) : Prop where
  tail : ∀ᶠ n in atTop, (c n).SmoothVac ∧ ∀ x, 1 ≤ rad x → c n x = LaunchBase.ref x
  tends : ∀ x, TendsCAt (order Target.r) atTop c LaunchBase.ref x

end Launch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
