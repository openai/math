module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Reserve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Power

/-!
# Axial start

ADS dann. For each office we select a reserve. Now take **any**
bat carrying the geometry and a joint data arm (paying the reserve);
we can go to auction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Engine Engine.Microwave Campaign

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Charter] [Zoom]

structure Mooring (i : G.Issue) (z : Slip) (o : Office (volume i)) (s : Flame o.a)
    (bat : Bat i) (k : Page (volume i)) : Prop extends Badge i z o where
  stable : Stable o s
  identity : o.Identity (reserve o s)
  charged : ∃ down, bat.Charged z o.oracle.venue down
  arm : Arm bat z o (reserve o s) k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
