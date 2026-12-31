module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorDefs

/-!
# Specification of ruling arcs
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Cyl Ray Set

/-- Ruling segment crossing the exterior work zone.

`a` is the arc start; it needn't be the start of `l.times`. -/
public structure XArc [Epoch] [Cur] (s : Side) (l : Ruling) (a b C : ℝ) : Prop where
  ab : a ≤ b
  length : b - a ≤ C
  times : Icc a b ⊆ l.times
  finish (t) (h : t ∈ l.times) : t ≤ b
  inlet (t) (h : t ∈ l.times) (h' : t ≤ a) : startX s (l.pt t) ≤ 0.1
  endcap : C⁻¹ ≤ postX s (l.pt b)
  cyl (t) (h : t ∈ l.times) : l.pt t ∈ tube 1
  slope (t) (h : t ∈ l.times) (h' : |postX s (l.pt t)| ≤ C⁻¹) :
    C⁻¹ ≤ fderiv ℝ (postX s) (l.pt t) (deriv l.pt t)
  future (t) (h : t ∈ l.times) :
    DifferentiableAt ℝ l.pt t ∧ deriv l.pt t 0 = 1 ∧
    Future (station.G s (l.pt t)) dtCov (deriv l.pt t)
  ray (u v) :
    dflow (station.wide s) u v (l.x u, l.dir u) = (l.x v, l.dir v)
  vel (u v) : dist (l.pt u) (l.pt v) ≤ C * |u - v|
  lip (u v) : dist (l.dir u) (l.dir v) ≤ C * |u - v|

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
