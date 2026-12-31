module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl.PulseRocketJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Peak

/-!
# Steering shapes

Shape attainable immediately before the spin pulse,
in an idealization in which short-pulse transitions are instantaneous.
We start from a round front (after a redshift stage),
and write `τ` for a short duration scale, `p` for
a vector of control parameters and `r` for the starting radius.

This interface is purely about the shape family. That the family can be
realized in vacuum (as a smooth limit) is expressed separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Edge Filter Topology
open scoped ContDiff

/-- Shape family indexed by `(τ,p,r)`, and marked angle. -/
structure Shape (N : ℕ) where
  front : ℝ × V N × ℝ → Front
  n0 : V 3

namespace Shape

variable {N : ℕ} (S : Shape N)

/-- First-order variation in duration, of the radius field
in Lagrangian representation (labels on the sphere). -/
def profile (p : V N) (n : V 3) : ℝ :=
  deriv (fun τ => (S.front (τ,p,2) n).2.1) 0

/-- First-order control at the central parameter. -/
structure Good : Prop where
  zero (p r) : S.front (0,p,r) = .round r
  smooth (p : V N) : ∀ᶠ z in 𝓝 ((0 : ℝ),p,(2 : ℝ)),
    Front.Smooth ∞ S.front z ∧ (S.front z).Regular
  peak : Peak (S.profile 0) S.n0
  jets : JetControl.OnSphere 7 3 (fun v n =>
    fderiv ℝ (fun p => S.profile p n) 0 v)

end Shape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket
