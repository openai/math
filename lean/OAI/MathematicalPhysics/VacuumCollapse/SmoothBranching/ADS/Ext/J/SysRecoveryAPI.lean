module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawWarm

/-!
# Low recovery theorem

ADS jbelt. After tuning, recovery via charge identities, residual
propagation, and trace matching. This takes as input the physical
comparison and Ward gain for the realized run (`Delivery`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section

open ZoomCalc Pod Recovery

/-- Recovery on the low zone (before rescue). -/
class RecoveryTheory [Request] [Design] [Forecast] : Prop where
  sleep [Zoom] {s : Stage} {c : Chamber} {b : Book} {R : Drive s b} {z : ℝ} {j : Metric}
    (h : R.Running c z j) (report : Report s R.row) {k : b.Net} (hk : Book.Net.FrameOK s k)
    (gear : Gear k ((R.tree c).tally (cap c) (fun _ _ => 1)) (100*c.p))
    {σ : Type} [Finite σ] (t : c.silent.Take σ) (dry : c.Dry t) (wears : c.Wears s t.g0)
    (delivery : Delivery s R.G c (cap c) R.speed (R.tree c) (R.defect c) t.g0 t.F) :
    c.Sleep s t.g0

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
