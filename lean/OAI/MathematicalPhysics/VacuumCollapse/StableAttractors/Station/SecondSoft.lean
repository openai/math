module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit

/-!
# Soft comparisons

A weak pseudodistance bound for making geometric choices before carving
the site jet. Includes integrated Hessians plus some weighted control of the metric Hessian near
the marked ray (after Taylor subtraction), for comoving asymptotics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cyl Set

variable {c : Source.Config}

/-- Metric in aligned coordinates, spatial offset from focus. -/
def softG (S : Station c) (t : ℝ) (x : X 3) : Mat 4 :=
  S.orbit.aligned (X.cons t (focus + x))

/-- Spatial jet at marked ray. -/
def softJet (S : Station c) (t : ℝ) :=
  tape (4 * c.N + 2) (S.softG t) 0

/-- Taylor remainder. -/
def softRem (S : Station c) (t : ℝ) :=
  S.softG t - (S.softJet t).eval

/-- Comparisons in Hessian, with a prescribed error gauge. -/
structure HessNear (w : ℝ → ℝ) (S T : Station c) : Prop where
  hess : ∀ s, ∀ x ∈ tube 1, dist (tape 2 (S.G s) x) (tape 2 (T.G s) x) ≤ w (x 0)
  rem : ∀ t x, ‖x‖ ≤ 0.01 →
    dist (tape 2 (S.softRem t) x) (tape 2 (T.softRem t) x) ≤ w t * ‖x‖ ^ (3 * c.N)

/-- Data for the soft topology. -/
structure soft (ε : ℝ) (S T : Station c) : Prop where
  nonneg : 0 ≤ ε
  v : S.v = T.v
  frame : ∀ t, dist (tape 5 S.frame t) (tape 5 T.frame t) ≤ ε
  metric : ∀ s, ∀ x ∈ tube 1, dist (tape 1 (S.G s) x) (tape 1 (T.G s) x) ≤ ε
  horizon : ∀ s x, rad x ∈ Icc 0.1 1 →
    dist (tape 1 (S.H s) x) (tape 1 (T.H s) x) ≤ ε
  jet : ∀ t, dist (S.softJet t) (T.softJet t) ≤ ε
  ray : ∀ t, dist (tape 15 (S.G .inner) (S.orbit.ray t))
    (tape 15 (T.G .inner) (T.orbit.ray t)) ≤ ε
  hess : ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t, 0 ≤ w t) ∧
    (∀ t, (∫ u in t..t+1, w u) ≤ ε) ∧ HessNear w S T

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
