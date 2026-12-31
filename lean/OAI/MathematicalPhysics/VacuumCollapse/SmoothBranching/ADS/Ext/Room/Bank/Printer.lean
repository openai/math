module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CivicSunTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee

/-!
# Carrying room checkpoints

Proofs for the call renderings at years after year zero, as used in
renewing the compact solution (ADS `rattach`). First we build the
actual readers for the checkpoints. To see correctness we reduce the
problem to matching the ingredients of the year's packet scenery,
in particular the year geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Bank

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open Ultra ZoomCalc Silo Harbor Station Stage Marshal

section Ramp

variable [Request] [Design] [Block] [Zoom] {a : Hall K} {r : Hy (Hall ℝ)}

theorem ramp_models (h : a.Link r) (hd : a.d ≠ 0) :
    Models (ramp a) (RoomRaw.ramp r) := by
  intro x hx y hxy
  have hl : Reads (a.level x) (r.level y) :=
    h.ann.a.mul ((h.ann.pitch hx hxy).sub h.ann.pdag)
  have b := h.d.pow (s 630)
  exact ((hl.sub (b.div (.ofNat 2) (by norm_num))).div
    (b.div (.ofNat 4) (by norm_num))
    (div_ne_zero (pow_ne_zero _ hd) (by norm_num))).smoothTransition

theorem inkpatch_models (h : Models (ramp a) (RoomRaw.ramp r))
    {g v : Cloth K} {g' v' : Hy (Cloth ℝ)}
    (hv : Models v v') (hg : Models g g') :
    Models (inkpatch a v g) (RoomRaw.inkpatch r v' g') :=
  fun _ hx _ hxy => (hv hx hxy).add ((h hx hxy).smul ((hg hx hxy).sub (hv hx hxy)))

end Ramp

variable [Request] [Design] [Forecast] [Block]

/-! ## The real calls -/

variable [Bell] [Aperture] [Vista] [AlmanacTables]

def wall (u : Input) : Cloth ℝ :=
  repair u.hall.ann u.venue

section Kernel
variable [Relay.Press] [D.Geo.Widget] [T.Disk.Engine]

def spool (u : Input) (l : Relay.Ledger ℝ) (k : Case) : Reel where
  lam := u.hall.lam
  menu _ := u.almanac.page
  X := u.almanac.X
  leaflet _ := u.almanac.leaflet
  lobby _ := lobbyRaw (imprint u) l k.survey
  cells := k.selection false
  prog := 0
  wall := wall u
  alpha := RoomRaw.ramp u.hall

section Brief

variable [RSky.Lamp] [Morn] [Shed] [Backdrop] [DawnStock] [Ell.Respond]

def upper (u : Input) : Relay.Ledger ℝ :=
  issue u (RoomRaw.inkpatch u.hall (wall u) u.sun)

def lower (u : Input) (s : Bus) : Relay.Ledger ℝ :=
  ⟨RoomRaw.inkpatch u.hall (wall u) (u.baseMist s), .blank⟩

@[instance_reducible]
def brief : Brief where
  hiLedger u _ _ := upper u
  loLedger u _ s := lower u s
  reel u _ s k := spool u (if k.upper then upper u else lower u s) k

end Brief

/-! ## Rendering criterion -/

section Receipt

variable [Inset] [Zoom]

/-- Match of the year and printer inputs. -/
structure Bearing (p : Packet) (u : Hy Input) : Prop where
  single : p.pair = false
  ticket [UIdx] : p.now.print = imprint u
  date : p.y.toAlmanac.Link u.almanac
  margin : p.hall.Margin p.y.X p.y.x
  hall : p.hall.Link u.hall
  fog : Models (p.wall 0) (wall u)
  ramp : Models (ramp p.hall) (RoomRaw.ramp u.hall)

variable {p : Packet} {u : Hy Input}

omit [D.Geo.Widget] [Inset] in
theorem Bearing.now (h : Bearing p u) (k : Case) {s} (ho : (p.roster k).occupied s) :
    s = .now := by
  cases s
  · exact absurd (p.pair_of_occupied k ho) (by simp [h.single])
  · rfl

theorem spool_link (h : Bearing p u) {k : Case} (hk : k.Regular)
    {l : Hy (Relay.Ledger ℝ)}
    (hl : ((p.brochure k .now).lobby k.survey 0).Link k.cells
      (lobbyRaw (imprint u) l k.survey)) :
    (p.docket k).Link 0 0 (spool u l k) where
  lam := (Reads.ofNat 3).neg.mul (h.hall.m.pow 2)
  menu := h.date.page
  menus _ ho := by
    obtain rfl := h.now k ho
    exact h.date.page
  X := ⟨_, h.date.X, h.margin.X_pos, h.margin.X_exact⟩
  leaflet _ ho := by
    obtain rfl := h.now k ho
    exact h.date.leaflet
  lobby _ ho := by
    obtain rfl := h.now k ho
    exact hl
  cells := Filter.Eventually.of_forall fun _ => congrArg k.selection h.single.symm
  prog _ _ _ _ _ _ := ModelsOn.const Reads.zero
  wall := h.fog
  alpha := by
    have e : Radial.slice (p.docket k).alpha 0 = ramp p.hall := by
      dsimp only [Packet.docket]
      rw [ite_eq_right (by simp [hk.1])]
      rfl
    rw [e]
    exact h.ramp

/-- Ability to replay the geometry from matched ledgers (at spectator zero). -/
def Skim (p : Packet) (k : Case) : Prop :=
  let b := p.brochure k .now
  ∀ l : Hy (Relay.Ledger ℝ), (b.ledger 0).Link l →
    (b.lobby k.survey 0).Link k.cells (lobbyRaw p.now.print l k.survey)

variable [RSky.Lamp] [Morn] [Shed] [Backdrop] [DawnStock] [Ell.Respond]
attribute [local instance] brief

theorem picture_of (h : Bearing p u) (t s : Hy Bus)
    (skim : ∀ k : Case, k.Regular → Skim p k)
    (hi : (p.now.hiLedger 0).Link (upper u))
    (lo : (p.now.loLedger 0).Link (lower u s)) :
    p.Picture u t s where
  print := h.ticket
  hi := hi
  lo := lo
  link {k} hk := by
    let ll : Hy (Relay.Ledger ℝ) := fun [_] => if k.upper then upper u else lower u s
    -- Make sure `ll` branches inside each index.
    apply spool_link (l := ll) h hk
    have H : ((p.brochure k .now).ledger 0).Link ll := by
      dsimp only [Packet.brochure, Packet.source, Office.brochure, ll]
      cases k.upper
      · exact lo
      · exact hi
    have lp := skim k hk ll H
    have e : ∀ [UIdx], p.now.print = imprint u := h.ticket
    simpa only [e] using lp

end Receipt

end Kernel

/-! ## The checkpoints -/

section Checkpoint

open Stage.Scenario
attribute [local instance] Scenario.calendar

variable [T.Glide.Early] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]
variable [FrontTheory]

theorem ramp_checkpoint : Models (ramp hall) (RoomRaw.ramp point.hall) :=
  ramp_models FrontTheory.link FrontTheory.conditions.coins.d.pos.ne'

variable [Warden.RepairTheory] [T.Glide.Safe]

theorem wall_checkpoint : Models quietWall (wall point) := by
  have a := T.Glide.Safe.holds.regular 0 (by simpa only [add_zero] using Scenario.stage)
  exact (Warden.RepairTheory.law a.toRegular venue).models
    FrontTheory.link.ann FrontTheory.venue_link

variable [RSky.Lamp] [Morn] [Shed] [Backdrop] [DawnStock] [Ell.KRespond] [Cast] [Hand]

theorem bearing_now [NomNow] (h : (Calendar.slip 0).age ≠ 0) :
    Bearing singlePacket point where
  single := rfl
  ticket := nowTicket_print h
  date := Scenario.link_here
  margin := FrontTheory.conditions.margin Calendar.today
  hall := FrontTheory.link
  fog := wall_checkpoint
  ramp := ramp_checkpoint

theorem bearing_tomorrow [NomNext] [NewStock] :
    Bearing tomorrowPacket point.next where
  single := rfl
  ticket := rfl
  date := Scenario.link 1
  margin := FrontTheory.conditions.margin Calendar.today.next
  hall := FrontTheory.link
  fog := wall_checkpoint
  ramp := ramp_checkpoint

attribute [local instance] brief
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]
variable [Ell.Respond] [Warden.Archive] [SunTheory]

theorem picture_now
    [NomNow] [NowTheory] [DawnProgram] [BoxOffice]
    (hl : lane = .main) (h : (Calendar.slip 0).age ≠ 0)
    (skim : ∀ k : Case, k.Regular → Skim singlePacket k) :
    singlePacket.Picture point Cast.token Hand.old := by
  refine picture_of (bearing_now h) _ _ skim
    ⟨?_, (NowTheory.ledger h 0).graze⟩ ⟨?_, Relay.Grazing.Link.blank⟩
  · dsimp only [singlePacket, nowOffice]
    rw [ite_eq_right h]
    exact inkpatch_models ramp_checkpoint wall_checkpoint (SunTheory.main hl).models
  · dsimp only [singlePacket, nowOffice]
    rw [ite_eq_right h]
    exact inkpatch_models ramp_checkpoint wall_checkpoint (BoxOffice.ticket hl).baseReel.models

theorem picture_tomorrow
    [NomNext] [NewStock] [Written] [Relay.Loom] [ExitTheory] [Station.After]
    (hl : lane = .main)
    (skim : ∀ k : Case, k.Regular → Skim tomorrowPacket k) :
    tomorrowPacket.Picture point.next Hand.incoming Written.new :=
  picture_of bearing_tomorrow _ _ skim
    ⟨inkpatch_models ramp_checkpoint wall_checkpoint (SunTheory.main hl).models,
     ExitTheory.copy.ledger.graze⟩
    ⟨inkpatch_models ramp_checkpoint wall_checkpoint (Station.After.shows hl).base,
     Relay.Grazing.Link.blank⟩

end Checkpoint

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Bank.brief

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Bank
