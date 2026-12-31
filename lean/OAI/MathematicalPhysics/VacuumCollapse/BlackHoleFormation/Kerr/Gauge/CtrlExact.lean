module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlLow
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor.API

/-!
# Exterior Kerr controller: exact recovery and parallel transport
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section
open SmoothBranching

open SmoothBranching.CEFE Ctrl Kerr.Thread SmoothBranching.CEFE.Thread Set
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Spatial restriction of the stationary Schwarzschild Killing connection. -/
def spK (y : V 3) (i : Fin 3) : TAlg →L[ℝ] TAlg :=
  Model.K (tx 0 y) i.succ

class CtrlExact [Ctrl] : Prop where
  measure_eq (a : Snapshot) (v : V 3 → TAlg) (p : V 4)
      (ha : ∀ y ∈ belt 0.01, ContDiffAt ℝ 2 a y)
      (hv : ∀ y ∈ belt 0.01, ContDiffAt ℝ 2 v y)
      (hI : ∀ y ∈ belt 0.01, (v y).act (Model.I (tx 0 y)) = 0)
      (he : ∀ y ∈ belt 0.01, ∀ i,
        a y i = connPd spK i v y + Model.derA (tx 0 y) p i.succ) :
    measure a = p
  prim_eq (a : Snapshot) (v : V 3 → TAlg)
      (ha : ∀ y ∈ belt 0.01, ContDiffAt ℝ 2 a y)
      (hv : ∀ y ∈ belt 0.01, ContDiffAt ℝ 2 v y)
      (hI : ∀ y ∈ belt 0.01, (v y).act (Model.I (tx 0 y)) = 0)
      (he : ∀ y ∈ belt 0.01, ∀ i, a y i = connPd spK i v y) :
    ∃ k, Anchor.Killing k ∧ ∀ y ∈ belt 0.008, prim a y = v y - k (tx 0 y)
  carry_deriv (s : ℝ) (z : V 4) (hz : x z ∈ Icc (-0.05) 0.8) (v : TAlg) :
    HasDerivAt (fun r => carry (s+r) (sp (flow r z)) v)
      (-(∑ i, X z i • Model.K z i (carry s (sp z) v))) 0

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge
