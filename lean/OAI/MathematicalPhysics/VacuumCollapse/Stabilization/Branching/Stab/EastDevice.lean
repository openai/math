module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeviceWorks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.EastDevice

/-!
# Erasure of gauge variation from device readings

In transferring physical tangent ranks into the stabilization problem,
the metric variation changes by a gauge term in each chamber separately.
The following condition concerns only the east windows and knobs.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Set SmoothBranching.Bichar
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- At the given reading a periodic gauge variation of the physical metric,
in expanding reduced coordinates, produces no signal up to knob adjustments.
This is only needed at the base of a stabilization run for the selected device. -/
def Gauge (d : EastDevice) (n : ℕ) (P : ℝ) (g : Met) (k : Hb.Knob → ℝ) : Prop :=
  ∀ {h : Met} {X : V 4 → V 4},
  MR.Form n univ P h → Function.Periodic X (tx P 0) → ContDiff ℝ n X →
  (∀ z ∈ interior eastWindow,
    h z = Coord.lieDeriv X g z + (2 * X z 0) • g z) →
  ∃ dk, ∀ i ∈ d.rows, d.dval g k h dk i = 0

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.EastDevice
