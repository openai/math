module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationChannel

/-!
# Station convergence on the calendar

Besides tests at levels YY and TicketLvl, we get genuine convergence
along cycles.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.AnnualOK

set_option autoImplicit false

open Filter Stab Ultra Param Code

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Channel] [Annual]
variable [Cal.DeviceOK] [Cal.ProgramOK] [StockOK] [ChannelOK] [AnnualOK]

lemma future_int [Cal.Running] : Ev (Tendsto
    (fun i : ℤ => (ticket (cal.label i), (actual (cal.label i)).req)) atTop future) :=
  promoteAt (f := fun q => (factory q, q)) (by ustd [StockOK.std_factory])
    ChannelOK.future_std (fun _ h => ChannelOK.future_near h)

lemma future_nat [Cal.Running] : Ev (Tendsto
    (fun i : ℕ => (ticket (cal.label i), (actual (cal.label i)).req)) atTop future) :=
  future_int.mono fun t => t.comp tendsto_natCast_atTop_atTop

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.AnnualOK
