module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlExact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp

/-!
# Exterior Kerr controller: high-order primitive estimate
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section
open SmoothBranching

open SmoothBranching.CEFE Ctrl MeasureTheory SmoothBranching.Gauge SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- The primitive gains at high frequencies modulo covariant curl. In
particular one doesn't pay an extra derivative on the Weyl curvature. -/
class CtrlHigh [Ctrl] : Prop where
  prim_est (a : Hy Snapshot) (w : Hy ℝ) (m : ℕ)
      (ha : Ev (∀ y ∈ belt 0.01, ContDiffAt ℝ ∞ a y))
      (hI : Ev (∀ y ∈ belt 0.01, ∀ i, (a y i).act (Model.I (tx 0 y)) = 0))
      (hlo : ∀ y : Hy (V 3), Ev (y ∈ belt 0.01) → jnorm 2 a y ≺₀ w)
      (ha' : jnorm (m-1) a ≺₀g[L2 (volume.restrict (belt 0.01))] w)
      (hc : ∀ i j,
        jnorm m (connCurl spK i j a) ≺₀g[L2 (volume.restrict (belt 0.01))] w) :
    jnorm m (prim a) ≺₀g[L2 (volume.restrict (belt 0.008))] w ∧
      ∀ i, jnorm m (fun y => connPd spK i (prim a) y - a y i)
        ≺₀g[L2 (volume.restrict (belt 0.008))] w

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
