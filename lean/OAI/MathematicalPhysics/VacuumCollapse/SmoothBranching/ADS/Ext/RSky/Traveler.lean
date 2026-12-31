module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Canopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Serve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Released
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Inscription
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Polish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitBorder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Letter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CivicSunTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.OpeningPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm

/-!
# Main-lane high solve and passage

Using the capsule with the updated graph, solving through the grazing
band, and amending the graph before continuing the stage. Cf. ADS,
roptic.

* `DeskTop`. Conditions from room/grazing geometry.
  Show that the correction to mix energy from a `Return`
  has exactly the properties we want of the passed energy.
* `Inbox`, `Ticket`, `cross`. How to run the solve from
  good capsule contents, or alternatively in the startup case.
  Result includes a log, to help write the outgoing capsule.
* `recall`, `record`, `send`. Diagnostics in the real checkpoint,
  and how the criterion reads and writes at the iteration's scales.
* `Traveler`, `Embark`. The run of a year for our main applications
  (also with a trivial alternative when no solves are needed).
  On the incoming side it gives an optical witness for the long-term
  output. On the outgoing side we get the designated change to the
  graph and an associated marker. Finally (`embark`), launch it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.KGrow
open ZoomCalc Set

/-! ## Returning a polish -/

namespace Wave
variable [Request] [Design] [Forecast]
variable [Block] [Zoom]

abbrev Screen := K → KV 4 → K

structure Shift (y z : Slip) : Prop where
  line : Plate.seam z.X ≤ Plate.line y.X
  low : Plate.seam z.X ≤ 0.1035

lemma idle {q : Hall K} {y z : Slip} (d : Screen) {P}
    (h : Plate.Clad (y.x*c 99.95) q y P) (s : Shift y z) :
    Passage q y z d P P 1 where
  polished := {
    works := h.works.mono (by eprice [y.pos])
    graph_periods := h.graph_periods
    mix _ := rfl
    zone _ _ _ _ := rfl
    axial := fun v _ ht hr => h.axial v _ ht (hr.trans s.line)
  }
  sky := {
    toMarker := Plate.Marker.one (by eprice [z.pos])
    tag := fun _ _ t => (t rfl).elim
  }
  paid := fun _ => by rw [sub_self]; exact Plate.Paid.zero
  target _ _ _ _ _ _ := rfl
  exactH _ _ _ _ := rfl
  radial _ _ _ h := (h rfl).elim
  disk _ := rfl

def paint (P : Plate.Suite K) (G : Plate.Family K) : Plate.Suite K :=
  fun v => ⟨(P v).S, (P v).H + G v⟩

abbrev heat (P : Plate.Suite K) : Plate.Family K := fun v => (P v).H

variable [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

structure DeskTop (a : Wave) (q : Hall K) (P : Plate.Suite K)
    (d : Screen) (b : Vane) : Prop where
  valid : a.Valid
  frame : a.Frame q
  shift : Shift a.y a.z
  lane : q.lane = .main
  scale : q.d = a.p.d
  mz : q.mz = 1
  clad : Plate.Clad (a.y.x*c 99.95) q a.y P
  awash : ∀ v z, b.Awash v z → 0.96 < d v (AxK.polar (Vane.full a.p z))
  blank : ∀ v, ∀ z ∈ Plate.slit,
    q.Scan a.y.X 0.02 z.1 → 0.088 ≤ q.R z.1 → q.R z.1 ≤ 0.245 → d v z.1 ≤ 0.96 →
    (P v).S =ᶠ[nhdsZ z] 0

namespace DeskTop
variable {a q P d b} (u : DeskTop a q P d b)
include u

lemma small : 4*Plate.tight q ≤ 0.001*q.s := by
  rw [Plate.tight, ite_eq_left u.lane, u.scale, u.frame.s, u.valid.s_eq]
  kgrow [u.valid.small]

lemma back [AxK.Theory] [Plate.Theory] (v) {z} (hz : z ∈ Plate.slit) :
    |q.R ((P v).back z).1 - q.R z.1| ≤ 0.001 := by
  have hs : 0 < q.s := u.frame.s.symm ▸ u.valid.ps.pos
  have hm := (u.clad.works.valid v).read.back_move hz (u.clad.neat v)
  rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  let x := ((P v).back z).1
  suffices |AxK.srad x - AxK.srad z.1| ≤ 2*Cart.size (x-z.1) from
    this.trans (by kgrow [u.small, hm.move])
  let hx := Reads.rep x
  let hy := Reads.rep z.1
  refine ((AxK.model_srad (mem_univ _) hx).sub (AxK.model_srad (mem_univ _) hy)).abs.le
    ((Reads.ofNat 2).mul (hx.sub hy).size) (.of_forall ?_)
  intro i
  refine (abs_rad_sub_rad_le ..).trans ((rad_le _).trans ?_)
  refine mul_le_mul ?_ (norm_sp_le (_ - _)) (norm_nonneg _) (by norm_num)
  norm_num [Real.sqrt_le_iff]

variable {C r G m} (h : a.Return q (heat P) b C r G m)
include h

lemma works : Plate.Works (a.y.x*c 99.99) (paint P G) :=
  let w := u.clad.works.mono (show _ ≤ a.y.x*c 99.99 by eprice [a.y.pos])
  ⟨w.mix, w.graph.add h.joint, w.safe⟩

lemma covered {v z} (hz : z ∈ Plate.slit) (hd : d v z.1 ≤ 0.96) : G v z = 0 := by
  by_contra e
  obtain ⟨p, hp, ha⟩ := h.awash v z hz e
  have s := u.awash v _ ha
  rw [Vane.full, Function.update_self, u.frame.s, mul_div_cancel₀ _ u.valid.ps.pos.ne',
    add_sub_cancel, Function.update_idem, Function.update_eq_self, hp] at s
  exact hd.not_gt s

lemma polished : Plate.Polished q a.y a.z P (paint P G) where
  works := u.works h
  mix _ := rfl
  graph_periods := {
    round := fun v t hr v' _ hz =>
      congrArg₂ (·+·) (u.clad.graph_periods.round _ _ hr v' hz) (h.round _ _ hr v' hz)
    spin := fun _ => by rw [u.mz]; exact spin_one _
  }
  zone v z hz g := by
    change _ + G v z = _
    rw [add_eq_left]
    by_contra e
    exact (by norm_num : ¬ (0.09:K) ≤ 6/1000) ((h.lower v z hz e).1.trans g.1.2)
  axial v z hz hr g θ :=
    congrArg₂ (·+·) (u.clad.axial v z hz (hr.trans u.shift.line) g θ)
      (h.axis v z hz (hr.trans u.shift.low) θ)

lemma tag : Plate.SkyTag q a.z ((paint P G) 0) m where
  regular := h.regular.mono (by rw [u.valid.next.x]; eprice [a.y.pos])
  time := h.time
  spin := by rw [u.mz]; exact spin_one _
  tag := fun z hz t => by
    obtain ⟨l, r, ax⟩ := h.texture z hz t
    exact ⟨(by norm_num : (92:K)/1000 ≤ 0.092).trans l, r.trans (by norm_num), ax⟩

variable [AxK.Theory] [Plate.Theory]

lemma target {z} (hz : z ∈ Plate.slit)
    (hs : q.Scan a.y.X 0.02 z.1) {v} (hd : d v z.1 ≤ 0.96) :
    (paint P G v).target z = (P v).target z := by
  have r := (u.clad.works.valid v).read
  rw [← sub_eq_zero, r.local_eq ((u.works h).valid v) hz (Filter.Eventually.of_forall fun _ => rfl)]
  simp only [paint, Pi.add_apply, add_sub_cancel_left]
  by_contra e
  obtain ⟨l, t⟩ := h.lower v _ (r.back_map.slit_mem hz) e
  obtain ⟨d₁, d₂⟩ := abs_le.mp (u.back v hz)
  rw [(r.still hz (u.blank v z hz hs (by kgrow [l, d₂]) (by kgrow [t, d₁]) hd)).1] at e
  exact e (u.covered h hz hd)

lemma dress : Passage q a.y a.z d P (paint P G) m where
  polished := u.polished h
  sky := u.tag h
  paid v := by
    rw [paint, add_sub_cancel_left]
    exact (h.paid v).mono (by eprice [a.y.pos])
  target v x hs hd ξ hu := u.target h (by
    intro e; change ξ = 0 at e; simp [e] at hu) hs hd
  exactH v z hz hd := by simp only [paint, Pi.add_apply, u.covered h hz hd, add_zero]
  radial v z hz hm := h.lower v z hz (by
    simp only [paint, Pi.add_apply] at hm; exact fun e => hm (by rw [e, add_zero]))
  disk h := (h u.lane).elim

end DeskTop
end Wave

namespace Wave
variable [Request] [Design] [Forecast] [Block] [Zoom]

lemma backing {a : Wave} {q P w} (h : Plate.Clad w q a.y P) (hw : w ≤ a.w 0) :
    a.Backing (heat P) :=
  ⟨h.works.graph.mono hw, h.graph_periods.round⟩

omit [Block] in
lemma backing_const {a : Wave} {F} (r : Plate.Regular (a.y.x*c 79) F)
    (t : Plate.Time a.y.time.inherited F) :
    a.Backing (fun _ => F) :=
  ⟨r.joint.mono (by eprice [a.y.pos]), fun _ _ h _ _ hz => t _ h.fast _ hz⟩

variable [Bell] [AlmanacTables] [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

/-- Incoming book/tray data used for later stages. -/
structure Inbox (a : Wave) (q : Hall K) (p : Plate K)
    (H : Plate.Family K) (C : Gauge) (r : Note) : Prop where
  backing : a.Backing (fun _ => p.H)
  offer : a.Offered (a.graph fun _ => p.H)
  book : a.Book (a.graph fun _ => p.H) C r (a.w 10) a.E a.y.X⁻¹
  clear : a.Clear C r (a.w 240) 0
  top : ∀ x ∈ slab a.core, 0.2407 ≤ x.c → C x = 0 ∧ r x = 0
  aura : a.Aura H C
  gain : Gain q a.y H (fun _ => p.H)

variable {a q p H C r} (u : Inbox a q p H C r) (v : a.Valid) (w : a.Window)
include u v w

lemma Inbox.welcome [MementoTheory] (h : a.capJet p) :
    ∃ b, Memorial a.p p (a.y.f * a.y.page.v 213) b := by
  obtain ⟨b, t⟩ := MementoTheory.issue a v p _ rfl (u.backing.joint.conic 0)
    (fun _ hz => (w.scene _ hz).here.band) u.offer u.book u.top h
  exact ⟨b, {t with jet := fun _ hz hf _ hc => (t.jet _ hz hf _ hc).mono (by eprice [a.y.pos])}⟩

/-- Priming the solve: a gauge we're starting from, and
the promised memorial if it's a later year. -/
structure Ticket (a : Wave) (p : Plate K) (H : Plate.Family K) (C : Gauge) (r : Note) : Prop where
  start : a.Startup (a.graph H) C
  clear : a.Clear C r (a.w 240) 0
  aura : a.Aura H C
  letter : a.y.age ≠ 0 → ∃ b, Memorial a.p p (a.y.f * a.y.page.v 213) b

lemma Inbox.ticket [GenericAPI.SizeTheory] [MementoTheory]
    {b m} (f : a.Frame q) (d : a.Border q H) (e : a.Bridge q H b m) :
    a.Ticket p H C r where
  start := .edit u.offer u.book (related_gain v f w u.gain) (d.axis u.clear u.aura)
  clear := u.clear
  aura := u.aura
  letter _ := u.welcome v w (e.cap _ _ rfl u.backing u.gain)

end Wave

namespace Wave
open Harbor
variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

lemma Morning.ticket [BorderTheory] [GenericAPI.SizeTheory] [ArcTheory]
    [AxK.Theory] [CartTheory] [Legacy.Begin] [Silo.Warden.LowTheory]
    {a q H} (u : Morning a q H) (d : a.Border q H) (p) :
    a.Ticket p H 0 0 where
  start := .initial
    (BorderTheory.free _ _ u.valid u.first u.port u.backing
      (fun _ => u.compare) (fun _ => u.hol))
    (d.lit u.broad.axial).1
    (fun _ hz _ => u.fix hz)
  clear := u.valid.clear_zero _
  aura := (d.lit u.broad.axial).2
  letter hy := (hy u.first).elim

variable [Zoom] [Plate.Theory] [AxK.Theory]
variable [ConsoleTheory]

/-- Solve and return after obtaining the starting data. -/
lemma cross {a q P through b} (u : DeskTop a q P through b)
    (h : Crystal.Choir a.p a.peak)
    (hm : a.morning)
    {m} (hc : a.Vista b m)
    (d : a.Border q (heat P)) (e : a.Bridge q (heat P) b m)
    {p C₀ r₀} (t : a.Ticket p (heat P) C₀ r₀) :
    ∃ Q s, Passage q a.y a.z through P Q s ∧ a.Log q (Q 0).H s := by
  obtain ⟨patch, C, r, k, g, rel, ahead⟩ :=
    ConsoleTheory.release a u.valid h d.offered t.start m hc.toCorrect (e.scan hm)
  obtain ⟨G, s, ret⟩ := e.issue rel g t.clear ahead t.aura
  exact ⟨paint P G, s, u.dress ret, heat P, G, b, patch, C, r, k, rfl, rel, ret⟩

end Wave

/-! ## Checkpoint and year -/

open Ultra Silo Stage Stage.Scenario Harbor
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast]
variable [Block] [Aperture] [Vista]

lemma eos [T.Glide.Early] [Morn] [Relay.Beacon] [Relay.Grain]
    [Room.Station.Backdrop] [Room.Station.DawnStock] [Ell.KRespond] [Room.Pilot]
    [T.Fill.DawnHub] [Warden.LowTheory] :
    Wave.Eos := by
  intro x hx
  rw [Room.Pilot.early (show |AxK.srad x - 3| ≤ 0.38 from hx.trans (by norm_num))]
  exact (T.Fill.DawnHub.holds.wholes x).healthy (by norm_num) (by kgrow [])

variable [Bell] [AlmanacTables]

/-- Raw view of what we check. -/
@[expose] public def glass [Plate.Gallery] [Legacy] (p : Input) (b : Bus) : Slide :=
  letI := p.world
  ⟨p.almanac, Crystal.peak, (Plate.Gallery.plate p.hall p.almanac b).H,
    Plate.Gallery.sky p.hall p.almanac b⟩

public section
variable [Plate.Gallery] [Legacy] [Capsule]

/-- Require the capsule in the main lane. -/
@[expose] def skyCheck : CheckTest :=
  fun p _ b => p.lane = .main → Capsule.check p.world (glass p b)

stage_check skyCheck
end

local notation "Y" => Calendar.slip 0
local notation "Z" => Calendar.slip 1

variable [Legacy] [Script]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

@[expose] public def year (i : ℤ) : Wave :=
  ⟨scenario, Calendar.slip i, Calendar.slip (i+1), Crystal.apex scenario⟩

omit [Aperture] [Vista] in
lemma standard_year (hy : (Y).age = 0) : (year 0).p = standard := by
  have he := Calendar.today.early (hy ▸ by decide)
  have w : (world : Hy UIdx) = fun [u : UIdx] => u := by
    funext u; exact Calendar.actual he
  change scenario = _
  rw [scenario, ite_eq_right he, w]
  rfl

omit [Aperture] [Vista] in
lemma year_valid [Morn] [Shed] [Forecast.Ready] [Stable]
    (l : lane = .main) {i} (hi : Calendar.Run i) : (year i).Valid where
  fits := by
    refine ⟨inferInstance, inferInstance, inferInstance, calendar, i, l, hi, ?_, rfl, rfl⟩
    change scenario = _
    unfold scenario
    split
    · rw [Calendar.dw_late ‹_›]; rfl
    · rw [Calendar.dw_early ‹_›]; rfl
  peak := Crystal.apex_near _
  safe := Stable.safe l
  optic := Stable.optic l

omit [Bell] [AlmanacTables] [Legacy] in
lemma hall_d : hall.d = scenario.d := rfl

omit [Bell] [AlmanacTables] [Legacy] in
lemma hall_mz (l : lane = .main) : hall.mz = 1 := by
  simp only [hall, arenaK, ite_eq_left l]

lemma year_frame [Morn] [Shed] [T.Glide.Early] [FrontTheory]
    {i} (v : (year i).Valid) : (year i).Frame hall where
  s := rfl
  eta := by
    refine le_trans ?_ FrontTheory.conditions.d_le_eta
    change (year i).d 254 ≤ (year i).p.d
    kgrow [v.small, v.d_eq 254]

omit [Aperture] [Vista] [Legacy] in
lemma year_shift : Wave.Shift Y Z := by
  have xeq : (Z).x = (Y).f := (Calendar.sendsTo Calendar.today).x
  have xs (i) : Calendar.Stamp (Calendar.slip i).x (Calendar.slip i).X⁻¹ := by
    simpa only [neg_neg] using! (Calendar.Tag.mon (-(Calendar.slip i).x)).inv
  constructor
  · rw [Plate.seam, Plate.line, div_eq_mul_inv 2]
    have : 2*(Z).X⁻¹ ≤ (Y).X⁻¹ := by kgrow [(xs 1).price, (xs 0).low, (xs 0).pos, (Y).pos, xeq]
    gcongr
  · rw [Plate.seam, div_eq_mul_inv 2]
    have : (Z).X⁻¹ ≤ 0.0001 := by kgrow [(xs 1).price, (Z).pos]
    linarith

variable [Plate.Gallery] [Morn] [Shed] [Capsule] [CapsuleTheory]

lemma recall [skyCheck.Read] [Cast] [Hand]
    (v : (year 0).Valid) (f : (year 0).Frame hall) (l : lane = .main) (hy : (Y).age ≠ 0)
    {p far m} (img : Plate.Image Plate.day0 Hand.old p far m)
    (t : Plate.Tagged hall Y p far m)
    (o : (year 0).Offered ((year 0).graph fun _ => p.H)) :
    ∃ C r, (year 0).Memory p.H m C r :=
  CapsuleTheory.read
    (s := fun [UIdx] => glass point Hand.old)
    ⟨v, hy, f, o, t.sky_marker.time, link_here, Crystal.apex_reads _, img.graph, img.sky_link⟩
    (by
      filter_upwards [Calendar.today.first, Hand.checkpoint] with i h e
      rw [Ext.Mark.shift_zero] at h
      exact skyCheck.Read.get _ _ _ (e (mt h.mp hy)) l)

lemma record
    (v : (year 0).Valid) (v' : (year 1).Valid) (f : (year 1).Frame hall)
    {b : Hy Bus} {p far m cur} (img : Plate.Image Plate.day1 b p far m)
    (o : (year 1).Offered ((year 1).graph fun _ => p.H))
    (t : Plate.Time (Z).time.inherited m)
    (g : (year 0).Log hall cur m)
    (eqn : ∀ z ∈ Plate.slit, 85/1000 ≤ hall.R z.1 → p.H z = cur z) :
    Ev (Capsule.check point.next.world (glass point.next b)) :=
  CapsuleTheory.save (z := Calendar.slip 2) (s := fun [UIdx] => glass point.next b) v
    ⟨v', (Calendar.sendsTo Calendar.today).age_ne_zero, f, o, t, Scenario.link 1,
      Crystal.apex_reads _, img.graph, img.sky_link⟩ g eqn

variable [skyCheck.Read] [Cast] [Hand] [TrayPlate] [MixPlate]
variable [D.Tail.CapeHands] [Room.Far] [Plate.Loom] [D.Tail.PBFeeds] [Plate.Portal]

local notation "H" => Wave.heat MixPlate.p

lemma inbox [BorderTheory] [GenericAPI.SizeTheory] [EngineTheory] [ArcTheory]
    (v : (year 0).Valid) (f : (year 0).Frame hall) (w : (year 0).Window)
    (l : lane = .main) (hy : (Y).age ≠ 0)
    (g : Gain hall Y H (Wave.heat TrayPlate.p)) :
    ∃ C r, (year 0).Inbox hall (TrayPlate.p 0) H C r := by
  have b : (year 0).Backing (Wave.heat TrayPlate.p) :=
    Wave.backing Plate.Portal.ready.toClad (by
      change (Y).x*c 94 ≤ (Y).x*_
      eprice [(Y).pos])
  have e : Wave.heat TrayPlate.p = fun _ => (TrayPlate.p 0).H :=
    funext fun k => congrArg Plate.H (Plate.Portal.static hy k)
  rw [e] at b g
  have o := (BorderTheory.border _ _ _ v f b).offered
  obtain ⟨_, _, t, img⟩ := Plate.Portal.tagged hy
  obtain ⟨C, r, m⟩ := recall v f l hy img t o
  refine ⟨C, r, b, o, m.book, m.clear v, m.top, ?_, g⟩
  refine m.aura v f w t.sky_marker.regular ?_
  intro k z hz lo hi hm
  apply Plate.Loom.axial k z hz hi
  rw [Plate.Portal.static hy]
  exact t.sky_axial z hz lo hi hm

end

/-! ## From the year witness to plate wires -/

variable [T.Glide.Early] [Lamp] [D.Geo.Widget] [Relay.Loom] [Cast] [NomNow]

public section

/-- Extra diagnostics used for the checkpoint. -/
class Route [PassPlate] [Mark] : Prop where
  log [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (year 0).Log hall (PassPlate.p 0).H Mark.sky

variable [TrayPlate] [MixPlate]

/-- A coherent amendment and a lens when the year has an incoming
checkpoint in the high band. -/
structure Traveler [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (P : Plate.Suite K) (m : Plate.Fn K) : Prop where
  polish : Passage hall Y Z (current.through 31) MixPlate.p P m
  log : lane = .main → (year 0).Log hall (P 0).H m
  letter : lane = .main → (Y).age ≠ 0 →
    ∃ b, Memorial scenario (TrayPlate.p 0) ((Y).f * (Y).page.v 213) b

/-- Yearly existence problem for the high normalizer. -/
class Embark : Prop where
  voyage [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : ∃ P m, Traveler P m

end

namespace Embark
variable [TrayPlate] [MixPlate] [e : Embark]
include e

opaque parcel [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    {z : Plate.Suite K × Plate.Fn K // Traveler z.1 z.2} :=
  Classical.choice (by
    obtain ⟨P, m, h⟩ := e.voyage
    exact ⟨⟨(P, m), h⟩⟩)

@[instance_reducible] public def pass : PassPlate where
  p := parcel.val.1

@[instance_reducible] public def mark : Mark where
  sky := parcel.val.2

public lemma letter : Letter where
  memorial := parcel.property.letter

public lemma route : letI := pass; letI := mark; Route := by
  let := pass
  let := mark
  exact ⟨parcel.property.log⟩

public lemma polish : letI := pass; letI := mark; Polish := by
  let := pass
  let := mark
  exact ⟨parcel.property.polish⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Embark.pass
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Embark.mark
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Embark.letter
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Embark.route
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Embark.polish

end Embark

variable [Morn] [Shed] [Forecast.Ready] [Stable] [FrontTheory]
variable [Plate.Gallery] [Capsule] [CapsuleTheory] [MixPlate] [BorderTheory]

/-! ## Dispatch -/

section
variable [PassPlate] [Mark] [Route] [Polish] [Written]

lemma send [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    {rule fin Q out far}
    (p : Plate.Peeled hall Y PassPlate.p Q)
    (h : Plate.Handover rule fin hall Y Z (Q 0) out)
    (img : Plate.Image Plate.day1 Written.new out far Mark.sky) :
    Ev (skyCheck point.next Hand.incoming Written.new) := by
  by_cases l : lane = .main
  · have v := year_valid l Calendar.today
    have v' := year_valid l Calendar.today.next
    have f := year_frame v'
    have o :=
      (BorderTheory.border _ _ _ v' f (Wave.backing_const h.valid.graph h.graph_time)).offered
    refine Ev.mono (record v v' f img o Polish.passage.sky.time (Route.log l) ?_) (fun e _ => e)
    intro z hz hr
    rw [← p.graph]
    exact h.high z hz hr
  · exact Ev.of_forall (fun e => (l e).elim)

public theorem sky_done [Relay.Press] [T.Disk.Engine]
    [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
    [NomNext] [Plate.Rules] [MixBed] [TrayCoat] [Passport.Still]
    [LastBed] [LastPlate] [OutBed] [OutPlate] [OutCoat] [Room.FarMark]
    [Bowl.Serve] [D.Tail.Canopy] [Plate.Released] : skyCheck.Write where
  done := by
    intro _ _ _ _ _
    exact send Bowl.Serve.peeled D.Tail.Canopy.plate Plate.Released.image

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.sky_done

end

/-! ## Obtaining the year's witness -/

variable [TrayPlate] [Room.Light] [skyCheck.Read]
variable [D.Tail.CapeHands] [Room.Far] [Plate.Loom] [D.Tail.PBFeeds] [Plate.Portal]
variable [Relay.Beacon] [Relay.Grain] [Room.Station.Backdrop] [Room.Station.DawnStock]
  [Ell.KRespond] [Room.Pilot] [T.Fill.DawnHub] [Warden.LowTheory]
variable [GenericTheory] [ArcTheory] [AxK.Theory]
variable [CartTheory] [WindowTheory] [Legacy.Begin] [MementoTheory] [EngineTheory]

local notation "H" => Wave.heat MixPlate.p

lemma ticket [z : Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (l : lane = .main) (g : (year 0).Backing H)
    (d : (year 0).Border hall H) {b m} (e : (year 0).Bridge hall H b m) :
    ∃ C r, (year 0).Ticket (TrayPlate.p 0) H C r := by
  have v := year_valid l Calendar.today
  have f := year_frame v
  have w := WindowTheory.glass _ v
  by_cases hy : (Y).age = 0
  · have hz := Calendar.zoom (Calendar.today.early (hy ▸ by decide))
    subst z
    have hp := standard_year hy
    have a : (year 0).Morning hall H :=
      ⟨v, hp, hy, w, WindowTheory.day _ v hy hp, f, g, Room.Light.broad l hy, eos⟩
    exact ⟨_, _, a.ticket d _⟩
  · obtain ⟨_, _, i⟩ := inbox v f w l hy (Room.Light.gain l hy)
    exact ⟨_, _, i.ticket v w f d e⟩

public theorem embark [Plate.Theory] [ConsoleTheory] [Horizon]
    [Room.SunTheory] [Crystal.orient.Read] :
    Embark where
  voyage := by
    intro _ _ _ _ _
    have p := Plate.Loom.clad
    by_cases l : lane = .main
    · have v := year_valid l Calendar.today
      have f := year_frame v
      obtain ⟨b, h, aw⟩ := Room.Light.vane l
      have u : (year 0).DeskTop hall MixPlate.p (current.through 31) b :=
        ⟨v, f, year_shift, l, hall_d, hall_mz l, p, aw, Room.Light.blank l⟩
      have g : (year 0).Backing H :=
        Wave.backing p (by rw [Wave.w, mul_zero, add_zero]; exact le_rfl)
      have c := Crystal.at_scenario
      obtain ⟨m, i⟩ := Horizon.main (year 0) b l rfl c.read v h.toLaunches
      have d := BorderTheory.border _ _ _ v f g
      have e := BorderTheory.bridge _ _ _ _ _ v f g h i
      obtain ⟨_, _, t⟩ := ticket l g d e
      have ms : (year 0).morning := fun _ => (Room.SunTheory.main l).shedHealthy
      obtain ⟨Q, s, a, r⟩ := Wave.cross u c ms i d e t
      exact ⟨Q, s, a, fun _ => r, fun _ => t.letter⟩
    · exact ⟨_, _, Wave.idle _ p year_shift, fun lm => (l lm).elim, fun lm => (l lm).elim⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.embark

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
