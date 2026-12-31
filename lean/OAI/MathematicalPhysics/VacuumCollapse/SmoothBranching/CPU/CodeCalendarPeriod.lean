module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary

/-! Feasibility of calendar period via computation of log 2. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

section
open Ultra Feas Param Cal

public lemma periodExec [Device] [DeviceOK] : PeriodExec where
  period := by
    have hp : Std TicketLvl periodUnit :=
      (DeviceOK.std_fw.map (fun g => max g.P 1)).mono YY_le_TicketLvl
    intro _ p W
    change Comp (plan p) W ((periodUnit : ℝ) * Real.log 2)
    refine (Comp.nat_std hp).mul (Comp.ofNat.log fun _ => ?_)
    exact .of_abs_le (.of_forall (show |(1:ℝ)| ≤ |2| from by norm_num))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.periodExec

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
