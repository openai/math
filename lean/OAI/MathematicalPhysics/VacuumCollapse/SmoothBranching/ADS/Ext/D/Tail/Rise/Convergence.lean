module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Rise.Procession
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Wake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud.PbGlide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud.RiseBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Remark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cravat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbEntry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Aura
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceSplice

/-!
# Renewal conclusion

* Picnic. The geometry really works. Cf. ADS dann on renewal,
  aperture, A and pitched chords.
* Tendered. Our authorization to claim the renewal advantage.
* Aura. Closing on the mixture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Rise

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Doors

/-! ## Outer cells

Here we have glider movement at relative precision or darkness. -/

section
open Ultra ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport Geo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

section
local notation "z" => Calendar.slip 1

variable [Relay.Press]

section
variable [Widget] [T.Disk.Engine] [Relay.Head]

/-- Wing and pen credentials for the angular wake. -/
structure Flies (b : Brochure) (q : Survey) (a : Year.Cell) : Prop where
  clear : Clear (folio b q) a
  tip (v e) : Tip q a ((b.stave q a v).wing e)

abbrev Issued (b : Brochure) (q : Survey) :=
  (folio b q).Valid probes toll (all b q)

abbrev Release (b : Brochure) (q : Survey) :=
  Issued b q → ∀ a ∈ outer (all b q), Flies b q a

end

/-! ## Relay wing credentials -/

open Relay Relay.Gulf Scope

abbrev OpenDay (b : Brochure) : Prop :=
  ∃ i w, Event Province.actual i b w

abbrev beam := trickle / 100

variable [Rider]

structure Launch (b : Brochure) (q : Survey) : Prop where
  home : Province.actual.OK
  day : OpenDay b
  quiet : Quiet b.nom
  angle : toll.wide + 1000 * b.slip.dialPrices.Δ ≤ beam
  tip {a} : Vessel q.crop a → a.rank = 4 → ∀ v e,
    Tip q a ((vessel b q.crop a v).wing e)

namespace Launch

variable {b : Brochure} {q : Survey} {a : Year.Cell} (l : Launch b q)
include l

theorem moor : b.hall = hall :=
  let ⟨_,_,d⟩ := l.day; d.hall

variable [T.Disk.Engine]
variable (ha : a ∈ outer (all b q))
include ha

theorem relay : sector b.hall.lane a = .relay :=
  sector_relay.mpr ⟨(mem_outer.mp ha).2, by rw [l.moor]; exact l.home.main⟩

theorem vessel' : Vessel q.crop a :=
  ⟨(mem_cells_relay (l.relay ha)).mp (mem_outer.mp ha).1,(mem_outer.mp ha).2⟩

variable [Widget]

theorem vessel_eq : b.stave q a = vessel b q.crop a := by
  funext v
  rw [Brochure.stave,Ticket.stave,l.relay ha]

section
variable [Head] [PiecerAll] [Harmony]

/-- Use the underlying relay recipe. -/
theorem piece (four : a.rank = 4) :
    ∃ r : Take, r.plays ∧ r.role = .fly ∧ r.b = b ∧ a = r.cell ∧
      b.stave q a = r.stave ∧ b.band q a = r.band := by
  obtain ⟨r,h,eq,i,_,rfl⟩ := take_exists b q.crop false (l.vessel' ha).1
  refine ⟨r,h,Role.rank_injective four,eq,rfl,?_,?_⟩
  · rw [l.vessel_eq ha,←i,←eq]
    exact funext r.press_stave
  · funext v
    rw [Brochure.band,Ticket.band,l.relay ha]
    simpa only [eq,i] using r.press_band v

end

variable [Forecast.Ready] [Pierhead]

theorem quiet_place (n : a.rank ≠ 4) {v x} (hx : x ∈ wake) :
    ¬Flare (b.stave q a v) x := by
  rw [l.vessel_eq ha]
  intro g
  obtain ⟨i,w,d⟩ := l.day
  have site := Pierhead.layout (s := ⟨i,b,w⟩) l.home d 0 (.inl rfl) (l.vessel' ha) g
  have rank := (l.vessel' ha).2
  have gap : a.rank.val ≠ 4 := fun h => n (Fin.ext h)
  by_cases k : (a.rank.val : ℤ) = 3
  · exact hx.2 (by
      have p : (y).dial.Admit b.hall.ann 1e9 x := site.pocket k
      rw [l.moor] at p
      exact p.mono (y).scale.Δ_pos.le (by norm_num))
  · have p : 4 * b.hall.d ^ s 630 ≤ b.hall.level x := site.high (by omega)
    rw [l.moor] at p
    linarith only [p,in_mouth l.home.main hx.1,bounds hx.1]

/-- Geometry of the wake wings in every outer cell. -/
theorem raw (v e) : Tip q a ((b.stave q a v).wing e) := by
  by_cases four : a.rank = 4
  · rw [l.vessel_eq ha]; exact l.tip (l.vessel' ha) four v e
  have h : Dark ((b.stave q a v).wing e) wake :=
    fun _ hx f => l.quiet_place ha four hx (.inr ⟨e,f⟩)
  unfold Tip
  split
  · exact ⟨h.fenced,h.whole.sub (fun _ hx => reaches hx.1),fun _ => h.whole⟩
  · exact ⟨h.fenced,h.whole,fun _ => h⟩

open Pen.Glass
variable [Head]

theorem gate (n : a.rank ≠ 4) (h : Issued b q) {x} (hx : x ∈ wake) (j : Sky) (k) :
    Gate ((folio b q).stave a j) k x ≤ 0 := by
  by_contra! p
  apply l.quiet_place (v := j 2) ha n ((valid l.quiet.ready).turned x hx j)
  cases k with
  | none => exact .inl p
  | some e =>
    obtain ⟨t,h',r⟩ := lamp_pad
      (((h.each (mem_outer.mp ha).1).quality.wing e).chart.legal j) p
    exact .inr ⟨e,t,h',by rw [←r]; exact (j.turn.pos_pos_symm _).symm⟩

end Launch

open Relay.Fly

variable [Cast] [T.Glide.Early] [RSky.Lamp] [NomNow] [Hand]
variable [Erosion]

theorem launch_now (hp : Province.actual.OK) (d : OpenDay current) (k : Quiet current.nom) :
    Launch current .full where
  home := hp
  day := d
  quiet := k
  angle := by
    change (y).year.η * c 60 + 1000 * (y).dialPrices.Δ ≤ _
    price_tail []
  tip ha f v e := by
    obtain ⟨i,w,d⟩ := d
    have h := Erosion.high (s := ⟨i,current,w⟩) hp d v ha.1 f
    obtain ⟨u,a⟩ := long_now k.ready (h.tide e)
    exact ⟨u,a,fun g => (g (.inr f)).elim⟩

theorem launch_ahead [NomNext] [TrayBed] [Warden.Next]
    (hp : Province.actual.OK) (d : OpenDay ahead) (now : OpenDay current)
    (k : Quiet ahead.nom) :
    Launch ahead .lite where
  home := hp
  day := d
  quiet := k
  angle := by
    change (y).year.η * c 60 + 1000 * (z).dialPrices.Δ ≤ _
    price_tail []
  tip ha f v e := by
    obtain ⟨i,w,d⟩ := d
    obtain ⟨i',w',d'⟩ := now
    have h := Erosion.high (s := ⟨i,ahead,w⟩) hp d v ha.1 f
    obtain ⟨u,a⟩ := long_next h ⟨⟨i',current,w'⟩,d',rfl⟩ Warden.Next.near e
    exact ⟨u,a,fun g => (g f).elim⟩

end

/-! ## Wing movement and glass -/

section
open Relay Relay.Gulf Relay.Fly Pen.Glass

theorem Quiet.still {g} (k : Quiet g) {a} (h : a ≤ beam) :
    cloud.Still footing a (1000 * (y).dial.a) (Passport.base g) where
  valid := valid k.ready
  pos := by doors [lengths]
  zone x hx := by change 2 * hall.level x ≤ _; doors [bounds hx.1]
  quiet := k.cart
  fee p d hx := by
    have t := sits k.ready hx
    have g : beam ≤ 0.004 * d := by price_tail [rates t.range]
    dsimp only [cloud,window]
    constructor <;> linarith only [g,h,t.pos]

namespace Launch

variable [Relay.Press] [Rider]
variable {b : Brochure} {q : Survey} {a : Year.Cell} (l : Launch b q)
include l

theorem ringlet : cloud.b = b.hall.ann := by rw [l.moor]; rfl

variable [Widget] [T.Disk.Engine] [Head]
variable [Pierhead] [Forecast.Ready] (ha : a ∈ outer (all b q))
include ha

theorem ride (e) (h : Echoes b.hall b.slip (Passport.base b.nom)
    (fun j => (Passport.stave (b.stave q a) j).wing e)) :
    Ride ((folio b q).ruling a e) := by
  intro made m hm
  refine (l.quiet.still le_rfl).wish l.ringlet h made paid.wide_nonneg l.angle le_rfl ?_ hm ?_
  · intro p d hp
    price_tail [rates (sits l.quiet.ready hp).range]
  · intro p t step _
    have g : Swoop ((b.stave q a 0).wing e) (cloud.b.pocketChart t) (cloud.b.pocketChart p) := by
      rw [l.ringlet,←stave_calm 0 (b.stave q a)]
      exact step.swoop _
    have k := l.raw ha 0 e
    unfold Tip at k
    split at k <;> exact k.fenced g

theorem four [PiecerAll] [Harmony] [Armor.Echo]
    (f : a.rank = 4) : Clear (folio b q) a := by
  obtain ⟨r,p,u,rfl,rfl,s,t⟩ := l.piece ha f
  have w := Armor.Echo.wake l.home u ⟨p,l.day⟩
  constructor
  · intro e; apply l.ride ha; rw [s]; exact w.echo e
  · have eq (j) : ((folio r.b q).lobby j).glass r.cell = Armor.glass r j := by
      change Pen.Glass.make _ _ (Passport.stave (r.b.stave q r.cell) j)
        (Passport.band (r.b.band q r.cell) j) = _
      rw [s,t]; rfl
    intro i j k x ξ hx _
    rw [eq,eq]
    refine w.still ?_ ξ j k i
    intro v x'
    rw [l.moor]
    refine fun d => l.quiet.near v x' (d.trans ?_)
    rw [abs_of_pos (bounds hx.1).1]
    doors [bounds hx.1]

variable [Pen.Glass.Theory]

theorem away (f : a.rank ≠ 4) (i : Issued b q) : Clear (folio b q) a where
  ride e _ m _ :=
    (valid l.quiet.ready).wish_dark m (fun j x hx g =>
      (bright_pos g).not_ge (l.gate ha f i hx j (.some e))) _
  glass k j j' x ξ hx _ := by
    have p (z) :
        (((folio b q).lobby z).glass a).χ k (x,ξ) = 1 ∧
        (((folio b q).lobby z).glass a).I k (x,ξ) = 0 :=
      Pen.Glass.Theory.make_off fun n _ => (l.gate ha f i hx z n).trans (by norm_num)
    exact ⟨(p j).1.trans (p j').1.symm,(p j).2.trans (p j').2.symm⟩

omit ha in
theorem release [PiecerAll] [Harmony] [Armor.Echo] :
    Release b q := by
  intro h a ha
  refine ⟨?_,l.raw ha⟩
  by_cases f : a.rank = 4
  · exact l.four ha f
  · exact l.away ha f h

end Launch

end

/-! ## Geometry of probes with respect to the relay -/

section
open Relay

theorem awake_year {b : Brochure} (h : Quiet b.nom)
    (hall_eq : b.hall = hall)
    (fee : wakeFee b.slip toll ≤ trickle / 100)
    {a} (ha : Tabs.ray a ∈ cloud.rays) : Wake b toll a := by
  have e : cloud.b = b.hall.ann := by rw [hall_eq]; rfl
  obtain ⟨_,j,p⟩ := (h.still fee).gentle e b.slip.dial ha
  cases j
  exact p

variable [Cast] [NomNow] [T.Glide.Early] [RSky.Lamp] [Hand] [Forecast.Ready]

theorem silent (hm : lane = .main) {x} (hx : x ∈ wake) : Silent current x :=
  ⟨(abs_of_pos (bounds hx.1).1).le.trans (in_mouth hm hx.1),
    fun g => hx.2 (g.mono (y).scale.Δ_pos.le (by norm_num))⟩

theorem aware [NomNext] [ArcTheory] (hm : lane = .main)
    (h : Quiet current.nom) (h' : Quiet ahead.nom)
    (o : Relay.Order) (i : o.e.y.b = current) (j : o.e.z.b = ahead) (t : o.toll = toll) :
    o.Aware probes := by
  rintro q ⟨hq,n⟩
  rw [t] at n
  have p := hq.resolve_left n
  obtain ⟨a,rfl,u⟩ := sailing h.ready p
  refine ⟨a,⟨u.arc,?_,?_,fun _ _ _ _ _ hu => ?_⟩,rfl⟩
  · rintro (_|_) <;> simp only [Ensemble.day, Bool.false_eq_true, ↓reduceIte, i,j]
    exacts [h.solid p, h'.solid p]
  · rintro (_|_) _ _ _ <;> simp only [Ensemble.day, Bool.false_eq_true, ↓reduceIte, t,i,j]
    exacts [awake_year h rfl awake_cost.1 p, awake_year h' rfl awake_cost.2 p]
  · rw [i]; exact silent hm (u.zone hu)

end

/-! ## The full combination -/

section
variable [Cast] [T.Glide.Early] [RSky.Lamp] [NomNow] [Hand]

theorem gambit (r : Ready) : cloud.Gambit steady footing where
  same := rfl
  valid := valid r
  margin := reserve r (by change (y).x / (y).page.v 244.85 ≤ _; price_tail []) _
  stride p d hp k := by
    dsimp only [cloud,window]
    constructor <;> linarith only [k,(sits r hp).pos]

theorem cleanG (r : Ready) : ClearG steady probes toll toll.η :=
  (gambit r).clear paid le_rfl

end

variable [Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]

namespace Whisk

variable [Warrant] [ArcTheory]
variable {b : Brochure} {q : Survey} {a : Year.Cell} (w : Whisk b q) (l : Wiring b.vintage)
include w

theorem cleanD :
    ClearD l q.mild probes toll (folio b q) (all b q) toll.η where
  valid := probes_valid
  nominal _ h := w.quiet.solid (h.1.resolve_left h.2)
  fair i ha e := (valid w.quiet.ready).fair (s := l.skein q.mild i e) w.ringlet
    (reserve w.quiet.ready w.yaw _) (w.cost l ha e) w.extra _

variable [Geo.Echo] [Pen.Glass.Theory]
include l

theorem flies (h : Issued b q) (ha : a ∈ inner (all b q)) : Flies b q a where
  tip := w.raw ha
  clear := by
    have post := placed l ha
    have good := valid w.quiet.ready
    constructor
    · intro e made m hm
      exact good.wish_short (l.spun q.mild (inner_cell ha) e) w.ringlet
        (fun z => post.holds z e) made
        (reserve w.quiet.ready w.yaw _) (w.cost l ha e)
        paid.wide_nonneg w.wide hm (w.leg l ha e)
    · have band (i) : (folio b q).band a i = fun _ => bandK b.slip := by
        change Passport.band (b.band q a) i = _
        rw [band_inner ha]; rfl
      exact fun j i k x ξ hx _ => good.unvarying h (mem_inner.mp ha).1
        (post.tiled 0) (fun i k => (band i).trans (band k).symm) i k hx ξ j

end Whisk

structure Load (b : Brochure) (q : Survey) : Prop where
  wired : Nonempty (Wiring b.vintage)
  whisk : Whisk b q

variable {b : Brochure} {q : Survey}

variable [Warrant] [ArcTheory]

theorem Load.cleanD (l : Load b q) :
    ∃ s : Wiring b.vintage, ClearD s q.mild probes toll (folio b q) (all b q) toll.η :=
  let ⟨s⟩ := l.wired
  ⟨s, l.whisk.cleanD s⟩

variable [Geo.Echo] [Pen.Glass.Theory]

theorem Load.flies (l : Load b q) (a : Release b q) (h : Issued b q) (i) (hi : i ∈ all b q) :
    Flies b q i := by
  obtain ⟨m⟩ := l.wired
  exact (inner_or_outer hi).elim (l.whisk.flies m h) (a h i)

variable [Cast] [T.Glide.Early] [RSky.Lamp] [NomNow] [NomNext] [Hand]
variable [E.Size] [G.Office] [Gallery] [G.Broker]
variable [Pen.Press] [Pen.Chief]

open G G.Head
variable [Camera] [Flute] [Heads] [CameraLaw] [Maker] [Company] [Jump]

/-- Thus it remains to discharge the year licenses. -/
theorem union (l : Load current .full) (l' : Load ahead .lite)
    (a : Release current .full) (a' : Release ahead .lite)
    (tour : Tour current ahead probes toll) (lam : Price 0 hall.lam) :
    Carrying ∧ Court := by
  have r := l.whisk.quiet.ready
  have early := l.flies a tour.now
  have late := l'.flies a' tour.ahead
  have g := gambit r
  constructor
  · exact {
      diploma := {
        year := by rintro (_|_) _ <;> rfl
        valid := by rintro (_|_); exacts [tour.ahead,tour.now]
        after := tour.after
        guest := tour.welcome.guest
        beats := tour.welcome.beats }
      earlier := tour.earlier
      credible := Gallery.get.credible
      now i hi := (early i hi).clear
      ahead i hi := (late i hi).clear
      guest j made _ hm := g.wish Gallery.get.credible paid j (made 0) hm hold
      wage h := g.wax h }
  · exact {
      ready := r
      early i hi := (early i hi).tip
      late i hi := (late i hi).tip
      guest_pair p _ := guest_pair r lam p
      guest_clean := guest_clean }

end

/-! ## Licenses through both years -/

section
open Ultra ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport Geo
open Relay Relay.Fly G G.Head

variable [Request] [Design] [Forecast]

theorem shoal [Widget] [Ward] [Scallops] [Zoom] {v : Vintage} (h : v.Fresh) (crop) :
    Shoal v crop :=
  fun ha e => ⟨_, h.swash.tide ha (v.eligible _ _ e)⟩

variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables] [Script]
variable [Cast] [NomNow] [NomNext] [T.Glide.Early] [RSky.Lamp]
variable [Widget] [Warrant] [Relay.Press] [Relay.Head] [T.Disk.Engine]
variable [ArcTheory] [Geo.Echo] [Forecast.Ready]
variable [Pen.Press] [Pen.Chief] [Pen.Glass.Theory]
variable [E.Size] [Office] [Gallery] [Broker] [Camera] [Flute] [Heads] [CameraLaw]
variable [Maker] [Company] [Jump]
variable [Ward] [Scallops] [Draw] [NextDraw]
variable [Rider] [Cordial] [PiecerAll] [Harmony] [Armor.Echo] [Erosion] [Gulf.Pierhead]
variable [TrayBed] [Warden.Archive] [Warden.Now] [Warden.Next] [Warden.Entry]
variable [Remark]

attribute [local instance] Scenario.calendar

public theorem makePicnic : Picnic where
  wake hm := by
    have r : Ready := Warden.Entry.budget.regular
    have s : Load current .full :=
      ⟨Draw.today.fresh.wiring,whisk_now r (shoal Draw.today.fresh _)⟩
    have t : Load ahead .lite :=
      ⟨NextDraw.later.fresh.wiring,whisk_ahead r (shoal NextDraw.later.fresh _)⟩
    have u := s.whisk.quiet
    have v := t.whisk.quiet
    have p := Cordial.ok hm
    have d : OpenDay current := ⟨_,_,Draw.today.relay hm⟩
    have d' : OpenDay ahead := ⟨_,_,NextDraw.later.relay hm⟩
    refine union s t (launch_now p d u).release (launch_ahead p d' d v).release
      (Remark.tour hm ?_) ?_
    · exact ⟨s.cleanD,t.cleanD,cleanG r,aware hm u v basket rfl rfl rfl⟩
    · exact p.conditions.coins.lam.price.mono
        (mul_nonneg (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)) (by norm_num))

end

/-! ## Authorization of proposal -/

section
open Ultra ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Cast] [NomNow] [NomNext]
variable [Geo.Widget] [Relay.Press] [Relay.Head] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
variable [E.Size] [G.Office] [T.Glide.Early] [RSky.Lamp]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [Picnic] [Geo.Echo.SlideTheory] [Tabs.Theory] [Pen.Glass.Theory] [Press] [DSL.ChartTheory]
variable [TrayBed] [TrayPlate] [TrayCoat] [G.Maker] [Foyer.Seal] [Orbital] [Bowl.InTab]
variable [Tender] [CoatStore] [Coat.Later] [Cravat]
variable [J.Anchor.Oracle] [J.Trainer.Lease] [Castoff]
variable [Warden.LowTheory] [ElemTheory] [TwoTable]
variable [ArcTheory]

theorem resource [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (b : Fabric) (hm : lane = .main) :
    Resource where
  toCourt := (Picnic.wake hm).2
  read k := b.read ((Picnic.wake hm).1.weather b.ready b.lambda) k
    (b.wears k ((valid b.ready).entry (b.clad k) (b.visible k).lifts (b.health k)))
  carry := Cravat.blank
  morning_quote := Bowl.InTab.offer
  fresh v x hx :=
    let c := bounds (bigger hx.1)
    Castoff.fresh v x (by rw [collar_eq]; exact c.2.1)
      (by doors [c,lengths])
      (fun n => hx.2 (n.mono (y).scale.Δ_pos.le (by norm_num)))

variable [Cal.ZoomTheory] [RawTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [Stave.Theory] [Invoice.Guarantee] [Foyer.ReceiptTheory] [SkipTheory] [Peel.DirtyTheory]
variable [Plate.Theory] [Dynasty] [VisorTheory] [Warden.RepairTheory]
variable [Warden.Home] [Warden.Tray] [Warden.Entry] [Warden.Next]
variable [T.Fill.Entry] [T.Glide.Safe]
variable [Plate.Gallery] [PBFeeds] [Plate.Portal]

attribute [local instance] makeCapeHands in
public theorem makeTendered : Tendered := chosen <| by
  intros
  by_cases hm : lane = .main
  · have c := resource fabric hm
    exact c.settle fabric Plate.Portal.ready hm (c.oracle fabric)
  · exact empty fabric (T.Glide.Safe.holds.orient.trans (ite_eq_right hm))

end

/-!
## Closing on the mixture

Here we can finally cash in the renewal. And we see how it fits
the coverage geography:
* in gaps towards low depth, we do have renewed accuracy;
* it can be reduced accuracy in the aperture at low depths, but
there we have next-year coverage through the second rank;
* further, away from that aperture we have it throughout the
reservation, regardless of the gaps.
-/

section
open ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport Campaign.Smear
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

abbrev scan := hall.Scan (y).X 0.02

def curtain (d : K) : Prop :=
  0.16e-6 * (z).dial.W ≤ d ∧ d ≤ 3 * (z).dial.Hdiam

theorem basin_of {x} (h : curtain (hall.level x)) : x ∈ basin.zone := by
  unfold curtain at h
  rw [region]
  doors [lengths,h]

theorem edge {x} (h : scan x) : 0.4e-6 * (z).dial.W ≤ hall.level x := by
  have a := h.1
  rw [Hall.front, collar_eq] at a
  linarith only [a, lengths.1]

theorem reserved {x} (hs : scan x) (hc : curtain (hall.level x))
    (ha : ¬(z).dial.Admit hall.ann 390 x) :
    x ∈ core ∧ upper x := by
  unfold curtain at hc
  refine ⟨⟨⟨edge hs, by doors [hc, lengths]⟩,
    fun a => ha (admit_forward (by norm_num) (by norm_num) a)⟩,
    .inr (fun n => ha (n.mono (z).scale.Δ_pos.le (by norm_num)))⟩

omit [Aperture] [Vista] in
theorem stop {k i : Year.Rank} (h : k ≤ i) :
    (z).year.stop k ≤ 14 * (z).year.P i := by
  have p : 0 < (z).year.f * (z).year.menu.v 234.5 := by price_tail []
  have pos : 0 < (z).year.p k := mul_pos p (by positivity)
  have grow : (z).year.p k ≤ (z).year.p i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) p.le
  unfold Year.stop Year.P
  split <;> linarith only [pos,grow]

section
variable [Cast] [T.Glide.Early] [RSky.Lamp] [Hand] [NomNow] [NomNext]
variable [Geo.Widget] [Relay.Press] [Relay.Head] [Relay.Loom] [Pen.Press] [T.Disk.Engine]

def far (x : K4) := hall.lane = .main ∧ hall.d ^ s 630 ≤ hall.level x

theorem coverage [Still] [Cover] [NextDraw] [Geo.Ward] [Geo.Scallops]
    (k : Year.Rank) {v x} (hs : scan x) (hf : ¬far x)
    (h0 : current.through 31 v x ≤ 0.96)
    (h1 : ahead.through ((k.val : ℤ) - 1) v x ≤ 0.99) :
    x ∈ core ∧ (k ≤ 2 ∨ upper x) := by
  obtain ⟨hm,g⟩ := Cover.get.adit v x hs (h0.trans (by norm_num))
  have p : 0 ≤ hall.level x := by doors [lengths, edge hs]
  rcases g with ⟨_,b,c⟩ | n
  · change hall.level x ≤ 2.2 * (y).dial.a at b
    refine ⟨⟨⟨edge hs, by doors [lengths,b]⟩,
      fun n => c (n.mono (y).scale.Δ_pos.le (by norm_num))⟩, ?_⟩
    by_cases e : k.val ≤ 2
    · exact .inl e
    right
    by_cases u : 0.39 * (z).dial.Hdiam ≤ hall.level x
    · exact .inl u
    right
    intro bad
    have w := Cover.get.waiver hm v x p (le_of_not_ge u)
      (bad.mono (z).scale.Δ_pos.le (by norm_num))
    have asc (j) (hj : 2 ≤ j) : ahead.through 2 v x ≤ ahead.through j v x := by
      change ahead.hall.lane = .main at hm
      simp only [Brochure.through,Ticket.through,mergeScore,hm,↓reduceIte]
      rw [ite_eq_left (by decide : (2:ℤ) < 3)]
      have s := NextDraw.later.fresh.swash.foam.mono false hj x
      split
      · exact s
      · exact s.trans (le_max_left ..)
    have := (w.trans (asc _ (by omega))).trans h1
    norm_num at this
  · exact False.elim <| hf ⟨hm, by
      change 2 * hall.d ^ s 630 ≤ hall.level x at n
      linarith only [n,p]⟩

end

section
variable [Cast] [Hand] [TrayBed]

structure Near (mix : Bed) : Prop where
  buffer : Buffer
  metric : ∃ h, Fix h ∧ ∀ v x, x ∈ basin.zone → mix v x = base h v x

namespace Near
variable {mix : Bed} (n : Near mix)
include n

theorem axial (v x) (hx : curtain (hall.level x)) (s) :
    mix v (AxK.rot s x) = AxK.rotM s * mix v x * (AxK.rotM s)ᵀ := by
  obtain ⟨_,k,e⟩ := n.metric
  rw [e v x (basin_of hx), e v _ (basin_of (by rwa [n.buffer.ready.rot]))]
  exact (n.buffer.basin_deck k).axial v x (basin_of hx) s

theorem wx [ArcTheory] (v p) (hp : p ∈ hall.ann.pocketBand) (hc : curtain (p 2)) :
    Hol (fun a : K × K4 => mix a.1 (hall.ann.pocketChart a.2))
      (disc aperture v ×ˢ box (window.widths window.dl) p) := by
  obtain ⟨_,k,e⟩ := n.metric
  obtain ⟨d,hp2⟩ := exists_exact (a := p 2)
    (ne_of_gt (by doors [hc.1, lengths]))
  have t : Test p d :=
    ⟨n.buffer.ready,hp,basin_of (by rwa [n.buffer.ready.chart hp]),hp2⟩
  refine ((n.buffer.basin_sound k).wx v p hp t.site d hp2).congr
      (fun q hq => (e _ _ (t.move hq.2).site).symm) |>.mono ?_
  refine Set.prod_mono (disc_anti (by price_tail [])) (box_anti ?_)
  intro i
  fin_cases i <;> exact mul_le_mul_of_nonneg_left t.range.2 (by norm_num)

theorem charge (v x) (hx : curtain (hall.level x)) {g : KMat 4 4}
    (h : Price ((y).f * (y).page.v 233.5) (TrayBed.g v x - g)) :
    Price ((y).f * (y).page.v 233.48) (mix v x - g) := by
  obtain ⟨_,k,e⟩ := n.metric
  rw [e v _ (basin_of hx)]
  change Price _ (TrayBed.g v x + _ - _)
  rw [add_sub_right_comm]
  exact (h.mono (by price_tail [])).add ((k.price v x).mono (by price_tail []))

end Near
end

/-- Far patches vanish on the whole buffer needed for motion. -/
theorem off [Forecast.Ready] {x} (hx : x ∈ basin.zone) :
    lane ≠ .main ∨ hall.level x ≤ hall.d ^ s 630 := by
  by_cases hm : lane = .main
  · exact .inr (by linarith only [in_mouth hm hx,bounds hx])
  · exact .inl hm

end

section
open scoped Nebula
open ZoomCalc Stage Silo Stage.Scenario Silo.Passport

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar

variable [TrayBed] [TrayPlate] [CapeHands] [Room.Far] [MixBed] [MixPlate]
variable [Forecast.Ready] [Warden.Blend] [Room.Splice]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

omit [MixPlate] in
theorem same (v x) (hx : x ∈ Nebula.basin.zone) : CapeHands.g v x = MixBed.g v x := by
  rw [Warden.Blend.formula, Room.Splice.support v x (off hx), add_sub_cancel_right]

end

variable [NomNow] [NomNext] [TrayCoat]
variable [T.Glide.Early] [RSky.Lamp] [Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [Foyer.Seal]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

omit [MixPlate] in
theorem near [Tendered] : Near MixBed.g := by
  obtain ⟨_,k,e⟩ := Tendered.proposal.metric
  exact ⟨Tendered.proposal.fabric.toBuffer, _, k, fun v x hx => by rw [←same v x hx, e]⟩

theorem closed [Relay.Loom] [Bowl.MixTab] [Plate.Loom] :
    Closing CapeHands.g CapeHands.heat aperture MixBed.g MixPlate.p where
  quote := Bowl.MixTab.offer
  metric v x hx := same v x hx.1
  works := Plate.Loom.clad.works
  phase v := by rw [Plate.Loom.mix]; rfl
  energy v q _ hx := by
    rw [Plate.Loom.mix]
    change _ + Room.Far.heat v q = _
    rw [Room.Splice.zero _ _ (off (Nebula.bigger (into hx).1)), add_zero]
    rfl

end

variable [Tendered] [Relay.Head] [Relay.Loom] [Bowl.MixTab] [Plate.Loom]
variable [J.Anchor.Oracle] [J.Trainer.Lease] [Castoff] [Still] [Cover]

variable [NextDraw] [Geo.Ward] [Geo.Scallops]

public theorem makeAura [ArcTheory] : Aura where
  near := by
    intro _ _ _ _ _ v k x hs h0 h1 hf
    have u := coverage k hs hf h0 h1
    have a := Tendered.proposal.fits closed v x u.1 (hall.coneWidth (Calendar.slip 0).X 0.02)
    rcases u.2 with h | h
    · exact a.1.mono le_rfl (stop h)
    · exact (a.2 h).mono le_rfl (stop (show k ≤ 31 by change k.val ≤ 31; omega))

  reserve v x hs hlo hhi ha := by
    have u := reserved hs ⟨hlo,hhi⟩ ha
    exact ((Tendered.proposal.fits closed v x u.1 _).2 u.2).mono le_rfl (by price_tail [])
  axial v x l h := near.axial v x ⟨l,h⟩
  charge v x l h := near.charge v x ⟨l,h⟩ (Castoff.charged _ _
    (by rw [Nebula.collar_eq]; doors [Nebula.lengths,l]) (by doors [Nebula.lengths,h]))
  wx v p hp l h := near.wx v p hp ⟨l,h⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.Rise.makePicnic
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.Rise.makeTendered
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.Rise.makeAura

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Rise
