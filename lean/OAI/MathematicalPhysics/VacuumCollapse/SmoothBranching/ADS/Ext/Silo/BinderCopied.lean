module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderOpen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Brokerage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Keep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTreaty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Atlas

/-!
# Reading and writing geometry

Once we have the annual licenses, we're set up to check
rendering at either side of a step (already-running year at
entry; next year at exit). We can read each sector separately,
including for angle cutoffs: to render a cutoff on a pen,
we just need the pen and its band, nomination and leaflet
setting. In this file we put the rendering properties together.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false

public section
noncomputable section

section
open Ultra ZoomCalc Stage
open Desk Passport Relay Warden

attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Head] [Rider]
variable [Cordial] [Treaty] [D.Geo.Ward] [T.Disk.Atlas]

/-- Rendering all staves and their bands. -/
private theorem cells_render [Zoom] [Desk] [Compact] [Scenario]
    {s : Stagebill} {q : Survey} {t} (h : Bid s q t)
    (lane : ∀ [UIdx], s.b.print.hall.lane = s.b.hall.lane)
    {r : Hy (Ledger ℝ)} {v} (hl : (s.b.ledger v).Link r)
    (a) (ha : a ∈ cells s.b.hall.lane q) :
    (s.b.toTicket.stave (s.b.ledger v) q a).Renders (staveRaw s.b.print r q a) ∧
    Models (s.b.toTicket.band (s.b.ledger v) q a) (bandRaw s.b.print r q a) := by
  cases i : sector s.b.hall.lane a with
  | inner =>
    simp only [Ticket.stave, Ticket.band, staveRaw, bandRaw, lane, i]
    obtain ⟨w⟩ := h.fresh.wiring
    refine ⟨w.renders _ ((mem_cells_inner i).mp ha).1, ?_⟩
    intro _ _ _ _
    exact h.fresh.dial.pi.pow 3
  | relay =>
    simp only [Ticket.stave, Ticket.band, staveRaw, bandRaw, lane, i]
    have m := h.lane.symm.trans (sector_relay.mp i).2
    exact Treaty.render (Cordial.ok m) (h.relay m) v r hl q.crop a ((mem_cells_relay i).mp ha)
  | disk =>
    obtain ⟨k,d⟩ := sector_disk.mp i
    exact (h.quay (h.lane ▸ d)).guide.render
      (mem_outer.mpr (show a ∈ all s.b q ∧ _ from ⟨ha,k⟩)) hl.nom

variable [D.Geo.Scallops] [Grain] [Peaks] [Loom] [Facia] [Lock] [Pen.Glass.Theory]

/-- Rendering a full survey. -/
private theorem copy [Zoom] [Desk] [Compact] [Scenario]
    {s : Stagebill} {t e} (h : Bid s .full t)
    (ed : Edition s.i s.b.toTicket Scenario.venue)
    (ev : Evidence e s.b .full t)
    (lane : ∀ [UIdx], s.b.print.hall.lane = s.b.hall.lane)
    {r : Hy (Ledger ℝ)} {v} (hl : (s.b.ledger v).Link r) :
    Copy s.b v s.b.print r where
  ledger := hl
  lobby := Ticket.lobbyRender _ ed.date h.fresh.leaflet hl.nom
    (fun _ ha => ev.valid.guarded ha v) (cells_render h lane hl)
  through := Ticket.through_models _ lane h.fresh.swash.renders
    (fun m => ((h.frame (h.lane.symm.trans m)).link hl).atlas)

open Stage.Scenario

variable [FrontTheory] [RSky.Lamp] [Archive] [Cast] [NomNow]

/-- Incoming: we indeed read with the printer data of a
year already running. -/
theorem copied [NowTheory] [Now] [Draw] [Current] : RenderTheory where
  copy h v := by
    have p : (fun [UIdx] => imprint point) = fun [UIdx] => current.print :=
      funext fun _ => (nowTicket_print h).symm
    rw [p]
    exact copy (today_bid .full) FrontTheory.now Current.get
      (fun [_] => nowTicket_lane) (NowTheory.ledger h v)

/-- Outgoing: ahead ticket, with next nomination on paper. -/
theorem filed [NomNext] [TrayBed] [OutBed] [Home] [Written]
    [NextDraw] [Next] [Keep] [Future] [RSky.Lit] : ExitTheory where
  copy := by
    intro _ _ _ _ _
    have l : (ahead.ledger 0).Link (paper point.next Written.new) := by
      simp only [ahead, ite_self]
      exact ⟨Keep.nominate.models, grazing_link (Calendar.slip 1) point.next.almanac⟩
    exact copy (later_bid .full) FrontTheory.next Future.get (fun [_] => rfl) l

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.copied
  SmoothBranching.ADS.Ext.Silo.filed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
