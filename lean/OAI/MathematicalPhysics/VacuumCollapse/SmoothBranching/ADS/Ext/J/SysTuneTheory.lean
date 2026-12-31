module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysNeutralTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawWarm

/-!
# Tuning at the junction

ADS jbelt. Once stationed by training, we tune to solve the reduced
equations in the loaded system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section

open ZoomCalc Pod

class TuneTheory [Request] [Design] [Forecast] [ResetKit] [Casting] : Prop where
  tune [Zoom] {s : Stage} {S : Seats} {G : Rest} {c : Chamber} {z : ℝ} {j : Metric}
    {r : S.Dock} {k : S.Net} {R : Drive s S.toBook} :
    Trainer.Eligible s G z → S.Ready s G .tanner → S.Station s G z .tanner j r →
    S.Chair s k → k.Valid s →
    R.toPrism = ⟨G, S.carrier s G, S.micro s⟩ →
    R.row = { r.row s G with thru := R.row.thru } →
    R.Running c z j →
    ∃ R' : Drive s S.toBook, R'.toPrism = R.toPrism ∧ R'.Running c z j ∧
      Recovery.Report s R'.row ∧ Gear k ((R'.tree c).tally (cap c) (fun _ _ => 1)) (100 * c.p)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
