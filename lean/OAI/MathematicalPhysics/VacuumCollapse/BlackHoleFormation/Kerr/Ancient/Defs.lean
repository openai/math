module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Domain
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.LinearDefs

/-!
# Classification of ancient perturbations: statement

On Schwarzschild, an ancient linearized solution modulo subtraction of varying
Kerr parameters, bounded with a weak decay condition on curvature, consists of
a Kerr parameter shift plus a pure gauge.

We only need the equation for the curvature of the Cartan connection, not
a differential equation on the Weyl variable. Using *Killing* connection to
write the linearization, we end up with a very simple equation:
`d_D a = insertJ w`. In addition, when subtracting a varying parameter,
a wedge term involving its rate of change appears.

This file states the theorem (`Classify`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient

set_option autoImplicit false
noncomputable section
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Set

open SmoothBranching.CEFE

@[expose] public section
open SmoothBranching

/-- Equations and regularity for the errors, with varying linearized Kerr parameter
already subtracted. `v` is the rate of motion of that parameter. -/
structure Error (T b : ℝ)
    (a : V 4 → Frm TAlg) (w : V 4 → Two LorAlg) (v : ℝ → V 4) : Prop where
  cd_a : ContDiffOn ℝ 20 a (dom T b)
  cd_w : ContDiffOn ℝ 20 w (dom T b)
  cd_v : ContDiffOn ℝ 20 v (Iio T)
  stab : ∀ z ∈ dom T b, ∀ i, (a z i).act (Model.I z) = 0
  weyl : ∀ z ∈ dom T b, Kerr.IsWeyl (w z)
  curl : ∀ z ∈ dom T b, ∀ i j,
    connCurl Model.K i j a z +
        (e4 i 0 • Model.derA z (v (z 0)) j - e4 j 0 • Model.derA z (v (z 0)) i) =
      insertJ (Model.I z) (on₂ (w z) ((Model.raw 0 z).A i).e ((Model.raw 0 z).A j).e)

/-- A gauge generator, preserving the tractor gauge. -/
structure Generator (T b : ℝ) (h : V 4 → TAlg) : Prop where
  cd : ContDiffOn ℝ 2 h (dom T b)
  stab : ∀ z ∈ dom T b, (h z).act (Model.I z) = 0

/-- Classification theorem. -/
class Classify : Prop where
  classify {T b : ℝ} {a w v}
    (lo : 1/2 < b) (hi : b ≤ 2/3)
    (eqn : Error T b a w v) (inner : InnerBound T b a) (outer : OuterBound T b w) :
    ∃ q : ℝ → V 4, (∀ t, t < T → HasDerivAt q (-v t) t) ∧
    ∃ h, Generator T b h ∧
      ∀ z ∈ dom T b, ∀ i, a z i = connPd Model.K i h z + Model.derA z (q (z 0)) i
  /-- If the connection and rate errors are zero then the curvature error is zero. -/
  zero {T b : ℝ} {a w v}
    (hi : b ≤ 2/3) (eqn : Error T b a w v)
    (ha : ∀ z ∈ dom T b, a z = 0) (hv : ∀ t, t < T → v t = 0) :
    ∀ z ∈ dom T b, w z = 0

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient
