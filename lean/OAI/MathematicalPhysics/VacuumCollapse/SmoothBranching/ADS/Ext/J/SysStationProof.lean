module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Dispatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRecoveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardSeal

/-!
# Station theorem (low zone)

ADS jbelt. Assembly through recovery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section

section

open Pod

theorem stationCore [Request] [Design] [Forecast] [Trainer.Neutral]
    [ResetKit] [ResetTheory] [Casting] [BrokerTheory] [NeutralTheory]
    [LoaderTheory] [ColdTheory] [PodTheory] [TuneTheory] [WardLow] [RecoveryTheory] :
    StationCore where
  solve ticket legal loader := by
    obtain ⟨S,ready,r,st⟩ := NeutralTheory.collect ticket.eligible legal
    have h := Cabin.boarding ticket.eligible ready st.aboard
    obtain ⟨k,chair,valid⟩ := ready.net h.isValid h.isCalm
    obtain ⟨R,e,run,rep,gear⟩ := Dispatch.tuned h st ticket loader chair valid
    obtain ⟨t,dry,doze,cargo,d⟩ := WardLow.delivery run rep
    have sleep := RecoveryTheory.sleep run rep valid.toFrameOK gear t dry doze.wears d
    exact ⟨S.toBook,h.valid.toValid,h.stock.wheel,R.speed,run.speed,t.g0,e ▸ doze,sleep,cargo⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.stationCore

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
