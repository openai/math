module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterStationConcord

/-!
# The tangential rate prescription on the limiting geometry

See observables (maximal Jacobi exponent). The rates in question are
in the sheet dynamics at the periodic ray of the limiting contracting
cylinder. Specifically they are rates of eigen-directions in its
angular dynamics.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false

open Bichar Geometry

/-- `g` is the limiting window metric with exponential conformal factor,
`P` the period and `z` the phase (slope coordinates) at time zero.

There is a periodic limiting sheet on which this ray is the source.
In particular, by `pole.axes`, the two expansion rates in the sheet
dynamics here are `b 0`, `b 1`; see `Axes` (tangents in two disjoint
strict cones with periodic normalized expansion). The smaller rate
is `κ * a`. -/
def Tangential (g : Met) (z : Slope.Z) (P κ a : ℝ) : Prop :=
  ∃ (h : Sheet) (g₀ : Met) (src sink : ℝ → V 3)
      (N : ℕ) (b : V 2) (k : ℝ),
    (∀ x, g x = Real.exp (2 * -(x 0)) • g₀ x) ∧
    h.Pole g₀ P N src sink κ b k ∧ Function.Periodic src P ∧
    (∀ t x, h.r t x < 1/8) ∧
    (∀ t, Slope.flow g 0 z t = toSlope g t (h.phase t (src t))) ∧
    b 0 = κ * a ∧ 0 < b 0 ∧ b 0 < b 1

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
