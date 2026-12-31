module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel.Coast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Castoff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Tray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHallRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.Costs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Peter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cravat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.WaxPB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.WaxExit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Canopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Keep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Released
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBowlOpening
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure

/-!
# Entry and exit via Wax

We tie together the steps at both ends: entry to this year's passes,
and egress to checkpoint with next year in view.

* `Castoff`: from-checkpoint case first. (`Weathercheck` implementation
  also here.)
* Generic earnings consequences.
* Start-up: wiring through to `Castoff`.
* Exit: wiring through `Canopy` and writing for storage.

## Reading the sleeve and establishing ingress claims

We deploy both the aperture screening method and the sleeve
reconstruction. Upon entering a year (after the initial year)
we read the incoming fields with the aid of the other reconstruction
formalisms in the iteration. This gives sharp widths, accuracy at
the sleeve, and thus special guarantees for ingress.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc Stage Silo

namespace Keel

open Ultra
section
variable [Request] [Design] [Forecast]

@[instance_reducible, expose] def makeWeathercheck [VisorTheory] [Geo.Locate] :
    Weathercheck where
  away r a := awayAngle r (VisorTheory.decoder.choose r a.dial 200)
  screen := by
    intro _ b s w r a h k
    let p := max s.dialPrices.Δ 1
    have hp : 0 < p := zero_lt_one.trans_le (le_max_right _ _)
    have hd : 0 < s.dial.Δ := mon_pos _
    have hl : Low p s.dial.Δ := (ExactPrice.mon _).low.mono (le_max_left _ _)
    obtain ⟨φ,v,m⟩ := VisorTheory.decoder.choose_spec h.regular hp hd hl
      (j := 200) (by norm_num) k.chart k.dial (Reads.ofNat 200)
    exact Scope.screen h k φ _ m
      (fun _ x => v.on (x.mono hd.le (by norm_num)))
      (fun _ => v.support)

end

open Hall.TestRender in
theorem compass [Zoom] : Compass where
  paid _ := exactPrice_unit
  lift _ := exists_raw_unit
  image _ h := by
    obtain ⟨ξ, r, u⟩ := exists_unit h; exact ⟨ξ, u, r⟩

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [T.Glide.Early] [RSky.Lamp]

variable [NomNow] [TrayBed] [TrayPlate] [TrayCoat] [J.Anchor.Oracle] [J.Trainer.Lease]
open J.Trainer

/-- Special ingress claims in the initial year. -/
class CastoffPB : Prop where
  both [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (h : (y).age = 0) :
    Sharp Scenario.ann y TrayBed.g ∧
    ∀ v, Sure Scenario.ann y (TrayBed.g v) Lease.now (Bowl.inPrize v) (TrayPlate.p v)

variable [PBFeeds] [Plate.Gallery] [Plate.Portal] [Warden.Home] [Warden.Tray]
variable [Bowl.Glaze] [Bowl.Cup]

variable [Plate.Theory] [T.Glide.Safe] [Forecast.Ready]
variable [Awning] [ArcticSleeve] [Arctic] [ArcticWax] [Warden.Wing]
variable [Weathercheck] [sleeveCheck.Read] [CastoffPB]

theorem both [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Sharp Scenario.ann y TrayBed.g ∧
    ∀ v, Sure Scenario.ann y (TrayBed.g v) Lease.now (Bowl.inPrize v) (TrayPlate.p v) := by
  by_cases h : (y).age = 0
  · exact CastoffPB.both h
  refine ⟨sharp_here h, fun v => ?_⟩
  have q : Quay point Hand.old (TrayBed.g v) (Bowl.inPrize v) (TrayPlate.p v) := by
    refine ⟨?_, Bowl.Cup.link h v, ?_⟩
    · rw [Warden.Tray.const h v]; exact (Warden.Tray.mount h).models
    · rw [Plate.Portal.static h v]
      obtain ⟨_,_,_,m⟩ := Plate.Portal.tagged h
      exact m.target
  exact q.read compass h
    (fun _ r x => by simpa only [add_zero] using Warden.Tray.paid.time r v x)
    (Bowl.Cup.period_time v)
    (fun t r z hz => by
      simpa only [add_zero] using Plate.Portal.ready.target_periods.round 0 t r v
        (Plate.band_subset_slit hz))

theorem makeCastoff : Castoff where
  axial v x l u t := both.1.axial v t x ⟨l,u⟩
  wx v q b l u d := both.1.wx v q d b ⟨l,u⟩
  charged v x l u := (both.2 v x ⟨l,u⟩).1
  fresh v x l u := (both.2 v x ⟨l,u⟩).2

end Keel
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Tail.Keel.makeWeathercheck
  SmoothBranching.ADS.Ext.D.Tail.Keel.makeCastoff

/-!
## Earnings at the ends

Generic consequences of improving through the annular wake.
We prepare for ingress in two ways:

* after start-up improvement, use the earnings directly;
* after the improvement into next year, prepare to pay on
  real data (which will suffice to meet earnings at ingress
  the following year).

This includes comparisons on price and on widths, both for
the direct use and for encoding.
-/

section

open ZoomCalc Stage Silo

namespace Keel
open scoped Doors XPay

open Ultra Wax

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Era} (h : e.Calibrated) {g : K → Cloth K} {p : Plate.Suite K}
  {prize : Vach} {reach : Reach}
variable (k : e.Earns g p prize reach)
include h

section
include k

theorem extra (v) :
    Extra e.ann e.y (g v) e.ga (prize v) (p v) := by
  intro x hx
  refine ⟨(k.top v x ?_).mono ?_, k.fresh v x hx⟩
  · constructor
    · exact (mul_le_mul_of_nonneg_right (by norm_num) h.W_pos.le).trans hx.1
    · exact hx.2.trans (show 300*e.a ≤ 3*e.u by doors [h.lengths])
  · xpay e.y.pos []

theorem sure (v) :
    Sure e.ann e.y (g v) e.ga (prize v) (p v) := by
  intro x hx
  obtain ⟨t,r⟩ := extra h k v x
    ⟨(mul_le_mul_of_nonneg_right (by norm_num) h.W_pos.le).trans hx.1,
      hx.2.trans (mul_le_mul_of_nonneg_right (by norm_num) e.a_pos.le)⟩
  exact ⟨t.mono (by xpay e.y.pos []),
    fun n => (r (fun o => n (o.mono (mon_pos _).le (by norm_num)))).mono
      ((Exchange.outer_gaps _).1.trans (Exchange.outer_gaps _).2).le⟩

open Hall.TestRender in
theorem entry (v) :
    Bowl.Entry e.y e.hall (reach v) (prize v) (p v) := by
  intro j x s r
  have a : (-0.01 : K) ≤ 0.005 := by norm_num
  exact (k.earns v j x
    ⟨((front_strictMono h.X_pos).monotone a).trans s.1,
     fun hl => (s.2 hl).trans ((rim_strictAnti h.X_pos).antitone a)⟩
    (r.trans (by norm_num))).mono
    ((coneWidth_strictAnti _ h.X_pos).antitone a) (mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg (mul_nonneg e.y.year.f_pos.le (Nat.cast_nonneg _)) (by positivity)))

end

omit h in
theorem grid {d} (hd : e.y.x * 10 ≤ d) :
    e.widths d ≤ Grid.rate (0.99*d) := by
  have m : e.y.x * (e.β + 0.023*e.w) ≤ e.y.x := by xpay e.y.pos []
  have y : e.ry d ≤ 0.687 * (0.99*d) := by
    apply max_le
    · linarith only [hd,e.y.pos]
    split <;> linarith only [hd,e.y.pos,m]
  have t := (e.tz_ry (show 0 ≤ d by linarith only [hd,e.y.pos])).trans y
  intro i
  fin_cases i
  · exact t
  · exact t
  · change e.rx d ≤ 1.095 * (0.99*d)
    have : 1.08*d ≤ 1.095*(0.99*d) := by linarith only [hd,e.y.pos]
    unfold Era.rx
    split
    · exact max_le this (by linarith only [hd,e.y.pos])
    · exact this
  · exact y

variable {r a} (f : Facility e.ann e.y r a)
include f

theorem cover {l} (u : Window e.y l) :
    0.04e-6 * e.W ≤ l ∧ l ≤ e.ceiling := by
  rw [Window,f.hem] at u
  change 5e-8 * e.W ≤ l ∧ l ≤ 600 * e.a at u
  unfold Era.ceiling
  split <;> doors [h.lengths,u]

include k

theorem sharp : Sharp e.ann e.y g := by
  constructor
  · intro v t x z
    exact k.warm.axial v x (cover h f (f.window (f.rim z))) t
  · intro v q d b u t
    have w := f.window (f.rim u)
    obtain ⟨_,d',l,_⟩ := f.span w
    rw [← t.uniq d'] at l
    have d0 : 0 ≤ d := by linarith only [l,e.y.pos]
    refine (k.warm.wx v q b ?_ d t).mono ?_
    · rw [Era.win, Set.mem_ofPred_eq, h.chart b]; exact cover h f w
    · have m := (grid l).trans ((Grid.rate_mono (by linarith only [d0])).trans (Facility.rate d0))
      exact Set.prod_mono (disc_anti (by unfold Era.mv; split <;> xpay e.y.pos []))
        (fun _ x i => (x i).mono (m i))

theorem fit [RawTheory] (t : e.pb = false) : Fit e.ann e.y (g 0) where
  lifts := (k.gross.width.freeze 0).lifts
  price x := (k.healthy 0 x).price
  symm := k.gross.symm 0
  time t' ht x := by
    have u : e.y.time.slow = 0 :=
      h.ytime.slow_zero (fun m => Bool.false_ne_true (t.symm.trans (h.pb.mpr m.2)))
    simpa only [add_zero] using k.gross.time (s := 0) (t := t') ⟨ht,by simp [u]⟩ 0 x
  axial t x z := k.warm.axial 0 x (cover h f z) t
  wx q d b w t := by
    obtain ⟨_,d',l,_⟩ := f.span w
    rw [← t.uniq d'] at l
    refine (k.warm.wx 0 q b ?_ d t).comp ((Hol.const 0).pair .id) ?_
    · rw [Era.win, Set.mem_ofPred_eq, h.chart b]; exact cover h f w
    · exact fun _ x => ⟨by simp, fun i => (x i).mono (grid l i)⟩

theorem clean_pb (v x) (hx : e.level x ≤ 100000 * (e.y.X ^ 10)⁻¹) :
    Price (e.z.x * e.z.page.v 227) (g v x - e.repair x) :=
  (k.clean v x (by
    rw [f.hem] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (by norm_num) e.a_pos.le))).mono
    (by xpay e.y.pos [h.step.x,h.step.page,h.zcut.page])

omit h in
theorem clean_exit (x) (hx : e.level x ≤ 1000000 * (e.y.X ^ 10)⁻¹) :
    Price (e.y.f * e.y.page.v 228) (g 0 x - e.repair x) :=
  k.clean 0 x (by rw [f.hem] at hx; rw [show (10:K)^6 = 1000000 by norm_num]; exact hx)

omit h f in
theorem gross_pb [RawTheory] : Warden.Gross (e.y.x * c 93) e.hall e.y.time e.venue e.fake g :=
  { k.gross with width := k.gross.width.mono (by unfold Era.wd; split <;> xpay e.y.pos []) }

theorem gross_exit [RawTheory] (t : e.pb = false) :
    Warden.Gross (e.y.x * c 75) e.hall e.y.time e.venue e.fake (fun _ => g 0) where
  width := by
    rw [← show e.wd = _ from ite_eq_right (by rw [t]; decide)]
    exact (k.gross.width.freeze 0).inert (Θ := K)
  symm _ := k.gross.symm 0
  fake _ := k.gross.fake 0
  time p _ := (fit h k f t).time _ p.1
  axial p _ := k.gross.axial p 0

omit h f in
theorem high (v x) (hx : 3 * e.u ≤ e.level x) (hu : 0 < e.u) :
    g v x = e.g v x ∧ ∀ ξ, (p v).H (x, ξ) = (e.plate v).H (x, ξ) :=
  ⟨k.thru v x ((mul_le_mul_of_nonneg_right (by norm_num) hu.le).trans hx),
    fun _ => k.thru_plate _ _ (fun h => not_le.mpr
      ((mul_lt_mul_of_pos_right (by norm_num) hu).trans_le hx) h.2)⟩

omit k f in
/-- Comparisons apply automatically far from the annular edge. -/
theorem far [Block] {dw} (nn : 0 ≤ dw)
    (c : Calendar.Stamp dw e.hall.d) (pat : e.y.Patterns dw)
    {x} (hx : e.hall.d ^ s 630 ≤ e.level x) :
    3 * e.u ≤ e.level x ∧ 2 * e.y.dial.Hdiam < e.level x := by
  have d := c.pow (s 630)
  have a : dw * s 630 ≤ dw * s 790 := by eprice [nn]
  have b := a.trans_lt pat.x_base
  constructor
  · refine le_trans (le_of_lt (Era.narrower (Era.times h.u_exact (Era.numeral 3)).price
      d.low d.pos (b.trans ?_))) hx
    unfold Era.du
    split <;> xpay e.y.pos [h.ycut.page]
  · refine (Era.narrower (Era.times e.y.H_price (Era.numeral 2)).price
      d.low d.pos (b.trans ?_)).trans_le hx
    simp only [Slip.dialPrices, Dial.fees]
    split
    · xpay e.y.pos [h.ycut.page]
    · xpay h.ycut.old_pos [h.ycut.rate,h.ycut.page]

end Keel
end

/-!
## Start-up via waxing

We take the start-up solution and improve it with Wax. Use the
generic earnings implications here, so a suitable plate is
available, and the metric achieves its global wages, as well as
our special wages near low depths. In particular this gives the
entry accuracy.
-/

section

open ZoomCalc Stage Silo

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [T.Glide.Early] [RSky.Lamp]

open Keel
variable [J.Anchor.Oracle] [J.Trainer.Lease]
variable [Plate.Rules] [NomNow] [Tender]

local notation "e" => Wax.beginYear Tender.g Tender.p Tender.f

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

structure StartPass (g : K → Cloth K) (p : K → Plate K) : Prop where
  cal : (e).Calibrated
  earnings : (e).Earns g p ((e).prize g) (e).reach
  warm : Plate.Warm Plate.Rules.vortex Plate.day0 hall y p

def voyage : (K → Cloth K) × (K → Plate K) :=
  Classical.epsilon fun r => StartPass r.1 r.2

end

@[instance_reducible, expose] def makePBFeeds : PBFeeds where
  g := voyage.1
  p := voyage.2

class Voyage [PBFeeds] : Prop where
  pass [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : (y).age = 0 → StartPass PBFeeds.g PBFeeds.p

attribute [local instance] makePBFeeds in
theorem makeVoyage [Starter] [G.Office] [WaxBasePB] [WaxPB] : Voyage where
  pass h := by
    have b := Starter.buyer h
    obtain ⟨g,p,s,t⟩ := WaxPB.finish h b
    exact Classical.epsilon_spec (p := fun r => StartPass r.1 r.2)
      ⟨(g,p), (WaxBasePB.base h b).anchor.toCalibrated,s,t⟩

variable [PBFeeds] [Voyage]

theorem makePB [RawTheory] [T.Glide.Safe] [Forecast.Ready] : PB where
  plate h := (Voyage.pass h).warm
  gross h := gross_pb (Voyage.pass h).earnings
  pair h := (Voyage.pass h).earnings.price
  warm h := clean_pb (Voyage.pass h).cal (Voyage.pass h).earnings facility_here

variable [TrayBed] [TrayPlate]
variable [ArcticSleeve] [Warden.Wing] [Plate.Gallery] [Plate.Portal]

theorem trayStartPass [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (h : (y).age = 0) :
    StartPass TrayBed.g TrayPlate.p := by
  rw [Warden.Wing.pb h, Plate.Portal.start h]; exact Voyage.pass h

variable [TrayCoat] [CoatStore] [Coat.Later] [Cravat]

omit [Relay.Loom] [Plate.Rules] [PBFeeds] [Voyage] [TrayPlate] [ArcticSleeve] [Warden.Wing]
    [Plate.Gallery] [Plate.Portal] in
theorem awarded [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (h : (y).age = 0) :
    Bowl.inPrize = (e).prize TrayBed.g := by
  unfold Bowl.inPrize Bowl.inBundle
  rw [Cravat.f_pb h]
  rfl

theorem makePeter : Peter where
  entry h v := by
    rw [awarded h]
    exact entry (trayStartPass h).cal (trayStartPass h).earnings v
  far h v x hi := (high (trayStartPass h).earnings v x hi (trayStartPass h).cal.u_pos).1
  phase h v z _ _ := congrFun ((trayStartPass h).earnings.mix v) z
  graph h v z _ hi := (high (trayStartPass h).earnings v z.1 hi (trayStartPass h).cal.u_pos).2 z.2

theorem makeCastoffPB [T.Glide.Safe] [Forecast.Ready] : CastoffPB where
  both h := by
    rw [awarded h]
    exact ⟨sharp (trayStartPass h).cal (trayStartPass h).earnings facility_here,
      sure (trayStartPass h).cal (trayStartPass h).earnings⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Tail.makePBFeeds
  SmoothBranching.ADS.Ext.D.Tail.makeVoyage
  SmoothBranching.ADS.Ext.D.Tail.makePB
  SmoothBranching.ADS.Ext.D.Tail.makePeter
  SmoothBranching.ADS.Ext.D.Tail.makeCastoffPB

/-!
## Egressing through waxing and writing the checkpoint
-/

section

open ZoomCalc Stage Silo

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [RSky.Lamp]
local notation "z" => Calendar.slip 1

variable [NomNext] [Plate.Rules] [LastBed] [LastPlate] [OutCoat]
variable [J.Anchor.Oracle] [J.Trainer.Lease]

open Keel

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

@[expose] def award (g : Cloth K) : Prize K KC :=
  let b : Bundle :=
    ⟨.one ahead.toTicket, fun _ => ahead.ledger 0, fun _ => ahead.ledger 0,
      hall.lam, fun _ => OutCoat.f, fun _ => g⟩
  b.prize 0

/-- Year-local canopy requirements plus two special guarantees for writing out. -/
structure Dispatch (g : Cloth K) (p : Plate K) : Prop where
  tucked : Bowl.Tuck z hall (fun j => ahead.through j 0) (award g) p
  plate : Plate.Handover Plate.Rules.island Plate.day1 hall y z (LastPlate.p 0) p
  gross : Warden.Gross ((z).x * c 75) hall (z).time venue (5 - (y).X⁻¹) (fun _ => g)
  price (x) : Price ((z).x * (z).page.v 225) (g x - LastBed.g 0 x)
  warm (x) : hall.level x ≤ 1000000 * ((z).X ^ 10)⁻¹ →
    Price ((z).f * (z).page.v 228) (g x - repairK hall.ann venue x)
  far (x) : Bowl.Far hall x → g x = LastBed.g 0 x ∧
    ∀ ξ, (x, ξ) ∈ Plate.slit →
      p.S (x, ξ) = (LastPlate.p 0).S (x, ξ) ∧ p.H (x, ξ) = (LastPlate.p 0).H (x, ξ)
  fit : Fit hall.ann z g
  extra : Extra hall.ann z g J.Trainer.Lease.incoming (award g) p

def dispatched : Cloth K × Plate K :=
  Classical.epsilon fun r => Dispatch r.1 r.2

theorem dispatched_of_exists (h : ∃ g p, Dispatch g p) : Dispatch dispatched.1 dispatched.2 := by
  obtain ⟨g,p,h⟩ := h
  exact Classical.epsilon_spec (p := fun r => Dispatch r.1 r.2) ⟨(g,p),h⟩

end

@[instance_reducible, expose] def makeOutBed : OutBed where
  g := dispatched.1

@[instance_reducible, expose] def makeOutPlate : OutPlate where
  p := dispatched.2

section
variable [OutBed] [OutPlate]

class Ice : Prop where
  out [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Dispatch OutBed.g OutPlate.p

variable [Ice]

theorem makeAsh : Ash where
  fit := Ice.out.fit

theorem makeCanopy : Canopy where
  tucked := Ice.out.tucked
  plate := Ice.out.plate
  gross := Ice.out.gross
  price := Ice.out.price
  warm := Ice.out.warm
  far _ h := (Ice.out.far _ h).1
  phase _ hr h := ((Ice.out.far _ h).2 _ hr).1
  graph _ hr h := ((Ice.out.far _ h).2 _ hr).2

end

variable [T.Glide.Safe] [Forecast.Ready]

theorem makeWrite [OutBed] [OutPlate] [Ice] [TrayBed] [Weathercheck] [Written]
    [Warden.Home] [Warden.Archive] [Warden.Keep] [Bowl.Glaze] [Bowl.Wash] [Plate.Gallery]
    [Room.FarMark] [RSky.Mark] [Plate.Released] :
    sleeveCheck.Write where
  done := by
    intro _ _ _ _ _
    exact Quay.write ⟨Warden.Keep.mount.models, Bowl.Wash.link, Plate.Released.image.target⟩
      compass Ice.out.extra

attribute [local instance] makeOutBed makeOutPlate in
theorem makeIce [Relay.Head] [G.Office] [RawTheory] [Ferry] [WaxBaseExit] [WaxExit] : Ice where
  out := by
    intro _ _ _ _ _
    apply dispatched_of_exists
    obtain ⟨w,p,h,u⟩ := Ferry.ready
    have cal := (WaxBaseExit.base w p h).anchor.toCalibrated
    obtain ⟨g,q,k,i⟩ := WaxExit.finish w p h
    have prize : award (g 0) = (Wax.leaveYear w p).prize g 0 := by
      unfold award; rw [← u]; rfl
    refine ⟨g 0, q 0, {
      tucked := by rw [prize]; exact k.earns 0
      plate := i
      gross := gross_exit cal k facility_next rfl
      price := fun x => (k.price 0 x).sub_trans (((h.price x).sub_symm).sub_trans (h.last x))
      warm := clean_exit k facility_next
      far := ?_
      fit := fit cal k facility_next rfl
      extra := by rw [prize]; exact extra cal k 0
    }⟩
    intro x hx
    have c : hall.Coins Calendar.dw := arenaK_coins ..
    obtain ⟨a,b⟩ := far cal Calendar.dw_nonneg c.d
      (Calendar.patterns hx.1 (Calendar.run (by decide))) hx.2
    have l := high k 0 x a cal.u_pos
    refine ⟨l.1.trans (h.far x b), fun ξ hξ => ?_⟩
    obtain ⟨s,t⟩ := h.remote (x,ξ) hξ b
    exact ⟨(congrFun (k.mix 0) (x,ξ)).trans s, (l.2 ξ).trans t⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Tail.makeOutBed
  SmoothBranching.ADS.Ext.D.Tail.makeOutPlate
  SmoothBranching.ADS.Ext.D.Tail.makeIce
  SmoothBranching.ADS.Ext.D.Tail.makeCanopy
  SmoothBranching.ADS.Ext.D.Tail.makeAsh
  SmoothBranching.ADS.Ext.D.Tail.makeWrite

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
