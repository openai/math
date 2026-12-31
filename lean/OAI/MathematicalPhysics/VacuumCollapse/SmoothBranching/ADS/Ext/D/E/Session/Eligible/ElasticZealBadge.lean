module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandCadence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.ElasticZealPay

/-!
# Eligibility of choke sessions

Public parameter tests (F.D8 and D9). The mint uses the budget clock
of the choke wage today, not end-of-day. Parameters need not be
restricted internally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc G.Head Place Engine.Aurora

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

structure Eligible (g : Roll b.page K) (n : Node b.page)
    (s : Session a) : Prop where
  fits : s.Fits n
  works : a.works s.cell n.job
  ap : Age.Ap b (n.date.val + 0.1) (a.y s.cell)
  booked : Age.book a s.cell n.job
  parent : Budget a g ((Age.wage n.date.val true).level b) n.job s.parent
  cash : Price (-b.dayT (n.date.val + 0.2)) (s.cash * b.cashUnit)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session
