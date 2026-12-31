module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.SteerAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray

open scoped Names

open_stabilization_methods

/-!
# Jordan lift

Hh3.1 and Hj5.2. For a slow generalized return mode, we need a
variation whose deck defect is that mode. There is no difficulty
if we allow arbitrary forcing, but here we also take care to make
both forcing and linearized constraint **smooth and flat**
approaching the red ray through the wedge.

The construction uses a time-polynomial lift (on remainder field
and slots), repair in smooth jets, playing back with the cusp,
and a final correction by indicial inversion.

We use an ordinary station with:
* `Strong`: control condition and constraints;
* `Vocal`: station and wedge in the high-regularity regime.
The input modes must obey the linearized constraints as well.

The complex argument `w` is a probe (realification).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set
open scoped ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances

variable {θ : Turf}

structure Faded (τ : Take θ) (M : Mold)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V 4 → E) : Prop where
  tip (t : ℝ) : f (τ.tip.tip t) = 0
  /-- Smooth and flat inside D; estimates on bounded time intervals. -/
  jet {x : Hy (V 4)} (hx : Ev (x ∈ M.D τ.view 2 2)) (ht : x 0 ≲ 1) (n : ℕ) :
    AllJetAt .base (‖x - τ.tip.tip (x 0)‖ ^ n) f x

section
variable [Tracks]

structure Link (τ : Take θ) (M : Mold) (z : ℂ) (x y : Cx (Song θ)) : Prop where
  plays (w) : τ.Plays (y w)
  rates (w) : (y w).rates = 0
  tape (w) : (y w).tape = 0
  defect (w) : Song.shift τ.P 1 (y w) - y (w * z) = x w
  force (w) : Faded τ M (y w).force.uncurry
  constraint (w) : Faded τ M (τ.scene.dC τ.u (y w).u).uncurry
  shift_force (w t) : (y w).force (t + τ.P) = (y (w * z)).force t
  shift_constraint (w t) :
    EqOn (τ.scene.dC τ.u (y w).u (t + τ.P)) (τ.scene.dC τ.u (y (w * z)).u t) Ha.ki
  linear : IsLinearMap ℝ (fun w => τ.scene.dC τ.u (y w).u)
  eqn (w t) : EqOn (τ.scene.dF τ.u (y w).u t) ((y w).force t) Ha.ki
  profile (w) : Ha.Profile 600 (y w).u
  smooth (w) {x} : x ∈ M.D τ.view 2 2 → ContDiffAt ℝ ∞ (y w).u.uncurry x

def JordanLift (τ : Take θ) (M : Mold) (z : ℂ) (x : Cx (Song θ)) :=
  ∃ y, Link τ M z x y

structure JordanChain (τ : Take θ) (z : ℂ) (x : ℕ → Cx (Song θ)) : Prop where
  finite : ∃ n, x n = 0
  step (n w) : Song.shift τ.P 1 (x n w) - x n (w * z) = x (n+1) w
  plays (n w) : τ.Plays (x n w)
  drive (n w) : (x n w).drive = 0
  clear (w) : ClearC τ (x 0 w)

end

class JordanAPI [Tracks] [Cusp.Engine] [Gear.Climate] : Prop where
  lift {θ : Turf} {s : Show θ} {M : Mold} {z : ℂ} {x : ℕ → Cx (Song θ)}
    (hs : Strong s.toTake) (hv : Vocal s s.toTake M) (hz : Heavy s.toTake z)
    (hx : JordanChain s.toTake z x) : JordanLift s.toTake M z (x 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray
