module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.QuietCenter

/-!
# Smooth centers have quiet pasts

Interface from the exterior attachment (matching/interpolating stationary
and perturbed bottoms) to the launch argument; see Ak, Za.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped ContDiff

class CentersQuiet [Target] [LaunchBase] : Prop where
  quiet : ∀ c, Launch.Centers c → ∀ᶠ n in atTop, QuietCenter (c n)

namespace Attach.Host

/-- Explicit version, keeping track of the marking change. -/
def Centered [Target] [LaunchBase] (m R : ℝ) (x : V 3 ≃ₜ V 3) : Prop :=
  ∀ f, Launch.Centers f → ∀ᶠ n in atTop,
    let e := (f n).flipK.pullback x.symm
    (∃ c K v, Quiet.Past ∞ m R e c K v ∧ Quiet.Aligned m R c) ∧
    e.StaticEnd m R

class CenterAPI : Prop where
  past [Target] [LaunchBase] {m R} {e : Data} {c K v} {x : V 3 ≃ₜ V 3}
    (mark : Marking x) (hx : ∀ z, R ≤ rad z → x z = z) (hr : 1 < R)
    (ref : e.pullback x = LaunchBase.ref.flipK)
    (leg : Quiet.Past 80 m R e c K v)
    (tail : e.StaticEnd m R) :
    Centered m R x

end Attach.Host

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
