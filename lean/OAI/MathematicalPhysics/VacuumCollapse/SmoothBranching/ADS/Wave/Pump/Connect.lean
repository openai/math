module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pump.Source
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Connecting to the solved station

Use G = 0 for the regular pump source. And for the spanning
comparison, bridge through the lit solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pump

set_option autoImplicit false

public section

open ZoomCalc Lab Screen Echo Pr

variable [Request] [Design] [Block] [Loom]
variable [OptNorm] [SecNorm] [Tidy] [Portal] [HubTheory] [Box.MotionTheory]

private theorem stint {v : Boat} {C p} (h : v.Port C false p) : Stint v.actual v.reg :=
  ⟨_, _, h.door h.base, rfl⟩

variable [Vapor] [Loft] [Through] [Turn] [Wish] [Cleared] [ClearedSuccess]

omit [HubTheory] [Box.MotionTheory] in
private theorem admitted :
    Cleared.boat.Admit Helm.natural (Loft.tray.trim (1+a₁)) false (1+a₁) :=
  ClearedSuccess.profile.admit _ (by rw [Room.hi]; price []) (by price [])

theorem makeSource : Source :=
  ⟨stint admitted.toPort, admitted.drive_zero admitted.toPort.base ClearedSuccess.profile.G⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pump.makeSource

variable [SolverOps] [TidyTheory] [SolverTheory] [PaletteTheory]
variable [KmanTheory] [ArcTheory]
variable [Source] [Seat] [SeatJoin] [Stamp] [StampJoin]
variable [Beacon] [Lit] [LitSuccess]
variable [Dress] [Draw] [DrawNear]

theorem makeSpanTheory : SpanTheory := by
  obtain ⟨v, hg, hs, hv, hd⟩ := DrawNear.boat
  have hx := LitSuccess.wake.near
  have ha : life - c 140 * lumen ≤ life - c 138 * lumen := by price []
  have hn : Cleared.boat.Near v (life - c 140 * lumen) :=
    ⟨(hd.q.sub_trans (hx.q.mono ha)).sub_symm,
      (hd.u.sub_trans (hx.u.mono ha)).sub_symm,
      (hd.speed.sub_trans (hx.speed.mono ha)).sub_symm,
      (hd.x.sub_trans (hx.x.mono ha)).sub_symm⟩
  apply span
  · rw [← hs, ← hg]
    exact stint hv
  · rw [← hs]
    change Price _ (Cleared.boat.speed.actual - v.speed.actual)
    rw [Speed.actual, Speed.actual, ← smul_sub]
    exact (((Price.mon lumen).div ExactPrice.pi_const.low).smul hn.speed).mono (by price [])
  · rw [← hg]
    exact fun θ x h => (admitted.toPort.reg_close hv (by price []) hn θ x h).mono (by price [])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pump.makeSpanTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pump
