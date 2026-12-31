module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.WaxExit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.WaxPassage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Curtain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Now
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Tray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Next
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.Dress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Rendition

/-!
# Wage and bearing of the year

In the geometry of the step, check eligibility both on
initiation and on leaving. Use the kit to run the wax, and conclude
the plate duties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Doors XPay

section
namespace Wax
open Ultra ZoomCalc Silo
open scoped Matrix
open Stage Stage.Scenario
open Calendar (slip)

/-! ## Paying out optics -/

namespace Era

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Era} (k : e.Calibrated)

open Plate

/-- Handing on axial points. In particular this can be used if we
had stronger axial symmetry than in the tender, as on year end. -/
theorem Earns.keep_axial {g p a r} (e' : e.Earns g p a r) (k : e.Calibrated)
    {v z} (hz : z ∈ slit) (h : AxialAt (e.plate v).H z) :
    AxialAt (p v).H z := by
  by_cases hx : z.1 ∈ e.win (0.11e-6 * e.W) (2.4 * e.u)
  · exact e'.axial _ _ hz (by rw [abs_of_nonneg (by doors [hx, k.lengths])]; doors [hx, k.lengths])
  intro θ
  rw [e'.thru_plate, e'.thru_plate v z hx]
  · exact h θ
  · change ¬ (_ ≤ e.level (AxK.rot θ z.1) ∧ e.level (AxK.rot θ z.1) ≤ _)
    rw [k.rot]
    exact hx

include k

theorem Calibrated.hem : hem e.y.X = e.a := by
  have pow (x : ℝ) (n : ℕ) : mon x ^ n = mon (x * n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, mon_add]
  rw [k.ycut.X, Plate.hem, ← inv_pow, ← mon_neg, neg_neg, pow, Nat.cast_ofNat]
  rfl

theorem Calibrated.low (pb : e.pb = true) : 3 * e.u < floorLevel e.y.X := by
  rw [floorLevel, k.hem, k.init pb, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (by norm_num) e.a_pos

variable [Block]

private theorem badge_low {r : Rule} {d : Date} (x : Reads e.y.X d.slip.X)
    {b} (h : Birth r d e.hall e.y b) (t : K) (i : b.frame.Inside t) :
    floorLevel e.y.X ≤ t := by
  have f : Reads (floorLevel e.y.X) (floorLevel d.slip.X) :=
    ((Reads.ofNat 10).pow 9).mul ((x.pow 10).inv (pow_ne_zero _ k.X_pos.ne'))
  have q : 0 ≤ b.frame.q := zero_le_one.trans
    (Reads.one.le h.link.q (h.dated.mono (fun s => s.toSane.q)))
  exact (f.le h.link.lo (h.dated.mono (fun s => s.lo_bound))).trans
    ((le_add_of_nonneg_right (inv_nonneg.mpr q)).trans i.1)

/-- The initial calibration places even 3u safely under the floor.
Thus the special marking for a newborn stamp can be kept through
the plate edit. -/
theorem debuts (pb : e.pb = true)
    {w} (gown : Clad w e.hall e.y e.plate) (blank : ∀ v, (e.plate v).S = 0)
    {r : Rule} {d : Date} (x : Reads e.y.X d.slip.X)
    (start : Debut r d e.hall e.y (e.plate 0).H)
    {g p a reach} (e' : e.Earns g p a reach) :
    Plate.Warm r d e.hall e.y p where
  works := by simpa only [plateOut, pb, ↓reduceIte] using e'.works
  graph_periods := e'.periods
  mix_periods := by
    simp_rw [e'.mix]
    exact gown.mix_periods
  neat v := by rw [e'.mix]; exact gown.neat v
  compact v := by rw [e'.mix]; exact gown.compact v
  near v := by rw [e'.mix, blank]; exact fun _ _ _ => rfl
  paid v := by rw [e'.mix, blank]; exact Plate.Paid.zero
  axial v z hz rr out := e'.keep_axial k hz (gown.axial v z hz rr out)
  debut :=
    { main := fun m z hz rr => e'.keep_axial k hz (start.main m z hz rr)
      disk := fun m => by
        obtain ⟨b, birth, mark, axial⟩ := start.disk m
        refine ⟨b, birth, mark.congr birth ?_, fun z hz rr miss =>
          e'.keep_axial k hz (axial z hz rr miss)⟩
        intro z _ i _
        exact (e'.thru_plate 0 z (fun live =>
          (k.low pb).not_ge ((badge_low k x birth _ i).trans
            (by doors [live, k.lengths])))).symm }

end Era

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Script]

attribute [local instance] Scenario.calendar

/-! ## Common yardsticks

`pole` is the radius past which the bed is set to venue; in
particular we want room to edit inside it.
-/

local notation "today" => slip 0
local notation "tomorrow" => slip 1
set_option quotPrecheck false in
local notation "pole" => (5 - (slip 0).X⁻¹)

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

private theorem coins : hall.Coins Calendar.dw :=
  arenaK_coins ..

private theorem lam : Price 0 hall.lam :=
  coins.lam.price.mono (by have := Calendar.dw_nonneg; positivity)

theorem scarp [T.Fill.Entry] (x) (hr : 6 ≤ Hall.radius x) :
    venue x = keta 4 :=
  T.Fill.Entry.holds.mink x ((by norm_num : (4 : K) ≤ 6).trans hr)

variable [Bell] [AlmanacTables]

omit [Aperture] [Vista] [Bell] [AlmanacTables] in
private theorem play : Calendar.Run 0 :=
  Calendar.run (by decide)

omit [Aperture] [Vista] in
theorem pole_length : 4 ≤ pole ∧ pole ≤ 6 := by
  rw [show (today).X⁻¹ = mon (today).x by
    rw [(Calendar.cut play).X, ← mon_neg, neg_neg]]
  refine ⟨?_, ?_⟩
  · have lt := Era.narrower (ExactPrice.mon (today).x).price
      (ExactPrice.one (A := K)).low one_pos (today).pos
    exact (show (4 : K) ≤ 5 - 1 by norm_num).trans (sub_le_sub_left lt.le _)
  · exact (sub_le_self _ (mon_pos _).le).trans (by norm_num)

section
variable [T.Glide.Early] [FrontTheory] [T.Fill.Entry]

private theorem bezel {x} (h : hall.ann.Near (hall.ann.pitch x)) :
    |Hall.radius x - 3| ≤ 0.00501 := by
  have hp := coins.s.pos
  have q : |hall.R x| ≤ 0.00501 :=
    sub_le_iff_le_add.mp (le_trans (abs_sub_abs_le_abs_sub _ _) (T.Fill.Entry.holds.reef x h))
      |>.trans (by norm_num)
  rw [Hall.R, abs_div, abs_of_pos hp, div_le_iff₀ hp] at q
  exact q.trans (mul_le_of_le_one_right (by norm_num) FrontTheory.conditions.s_le_one)

private theorem tucked {x} (h : hall.ann.Near (hall.ann.pitch x)) :
    Hall.radius x < pole :=
  (lt_of_le_of_lt (sub_le_iff_le_add.mp (abs_le.mp (bezel h)).2)
    (by norm_num : (0.00501 : K) + 3 < 4)).trans_le pole_length.1

end

private theorem repaired [RawTheory] [Warden.Entry] (w) (hw : Warden.stipend today ≤ w) :
    Warden.Gross w hall (today).time venue pole (fun _ => repairK hall.ann venue) := by
  have h := Warden.Entry.budget.paid.toGross
  exact { h with
    width := h.width.mono hw
    fake := fun v x r => h.fake v x (pole_length.1.trans r) }

/-- Specialize to one slice when moving to next year's periods. -/
private theorem carry [Forecast.Ready] [RawTheory] {w r bed}
    (h : Warden.Gross w hall (today).time venue r bed) (v : K) :
    Warden.Gross w hall (tomorrow).time venue r (fun _ => bed v) where
  width := (h.width.freeze v).inert (Θ := K)
  symm _ := h.symm v
  fake _ := h.fake v
  axial hz _ := h.axial hz v
  time k _ x := by simpa only [add_zero] using h.time (Calendar.next_round play k.fast) v x

end

variable [Bell] [AlmanacTables] [Forecast.Ready] [Cast] [RSky.Lamp]
variable [J.Anchor.Oracle] [J.Trainer.Lease]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-! ## For next year -/

namespace Tomorrow
variable [NomNext]
variable {u : K} (g : Cloth K) (p : Plate K) (f : Coat K KC)

local notation "e" => nextYear u g p f

variable (pos : 0 < u) (size : ExactPrice
  ((tomorrow).x * (((today).page.v 230.65 : ℝ)⁻¹ + 0.05 * ((today).page.v 230.75 : ℝ)⁻¹)) u)
include pos size

variable [T.Fill.Entry]

theorem calibrated : (e).Calibrated where
  ycut := Calendar.cut play.next
  zcut := Calendar.cut play.next.next
  step := Calendar.sendsTo play.next
  ytime := Calendar.timing play.next
  ztime := Calendar.timing play.next.next
  pb := by
    change false = true ↔ (slip (0+1)).age = 0
    have := (Calendar.sendsTo play).age
    exact iff_of_false (by decide) (by omega)
  u_pos := pos
  init h := nomatch h
  exit _ := size
  regular := T.Fill.Entry.holds.regular.mono
    ((T.Fill.Entry.budget 1 play.next).trans (show _ ≤ Warden.stipend tomorrow by
      unfold Warden.stipend
      xpay (tomorrow).pos []))
  lam := lam
  mz_pos := coins.mz.pos
  integer := coins.mz_int

private theorem near_size :
    10 * (e).DL ≤ ((today).X ^ 10)⁻¹ := by
  have k := calibrated g p f pos size
  rw [(Calendar.cut play).X, ← inv_pow, ← mon_neg, neg_neg]
  apply le_of_lt
  refine Era.narrower (Era.times k.DL_exact (Era.numeral 10)).price
    ((ExactPrice.mon _).pow 10).low (pow_pos (mon_pos _) 10) ?_
  rw [Nat.cast_ofNat]
  change _ < 2 * ((tomorrow).x * db (today).page)
  rw [show (tomorrow).x = (today).f from (Calendar.sendsTo play).x]
  xpay (today).pos []

variable [TrayBed] [Warden.Next]

theorem footing [RawTheory] [Warden.Entry]
    [NomNow] [Warden.Home] [Warden.Tray]
    [T.Glide.Early] [FrontTheory] [ArcTheory] :
    (e).Footing := by
  have k := calibrated g p f pos size
  have n := near_size g p f pos size
  refine
    { toCalibrated := k
      gross := carry Warden.Next.paid.toGross 0
      healthy := fun _ => Warden.Next.paid.healthy 0
      quiet := fun _ x hx => Warden.Next.near 0 x (hx.trans (by doors [k.lengths, n]))
      repaired_gross := carry (repaired (e).wd ?_) 0
      base := ?_
      charged := J.Trainer.Lease.incoming_charged
      pocket := Geo.Spring.chart k.regular
      far := fun hx => tucked (k.near (by doors [k.lengths, hx])) }
  · change Warden.stipend today ≤ (tomorrow).x * c 75
    rw [show (tomorrow).x = (today).f from (Calendar.sendsTo play).x, Warden.stipend]
    xpay (today).pos []
  · intro _ x hx
    exact ((Warden.Next.pair 0 x).sub_trans
      ((Warden.Tray.warm 0 x (hx.trans (by doors [k.lengths, n]))).mono
        (by xpay (tomorrow).pos []))).sub_symm

end Tomorrow

/-! ## At startup -/

variable [NomNow] [T.Glide.Early]

namespace Today
open scoped Era

variable (g : K → Cloth K) (p : K → Plate K) (f : K → Coat K KC)
local notation "e" => beginYear g p f

section
variable [Warden.Entry] (hy : (today).age = 0)
include hy

theorem calibrated : (e).Calibrated where
  ycut := Calendar.cut play
  zcut := Calendar.cut play.next
  step := Calendar.sendsTo play
  ytime := Calendar.timing play
  ztime := Calendar.timing play.next
  pb := iff_of_true rfl hy
  u_pos := mul_pos (by positivity) (e).a_pos
  init _ := congrArg (· * (e).a) (by norm_num : (1e7 : K) = 10^7)
  exit h := nomatch h
  regular := Warden.Entry.budget.regular
  lam := lam
  mz_pos := coins.mz.pos
  integer := coins.mz_int

theorem footing [RawTheory] [Warden.Archive] [Warden.Now]
    [T.Fill.Entry] [FrontTheory] [ArcTheory] :
    (e).Footing := by
  have k := calibrated g p f hy
  have nom : (e).nom = fun _ => (e).repair :=
    funext (Warden.Now.zero hy)
  refine
    { toCalibrated := k
      gross := nom.symm ▸ repaired _ le_rfl
      healthy := Warden.Now.paid.healthy
      quiet := fun v x hx => by
        rw [nom]
        exact Warden.Entry.budget.central x (hx.trans k.ann_scale.1)
      repaired_gross := repaired (e).wd ?_
      base := fun v x _ => by rw [nom, sub_self]; exact Price.zero
      charged := J.Trainer.Lease.now_charged
      pocket := Geo.Spring.chart k.regular
      far := fun hx => tucked (k.near (by doors [k.lengths, hx])) }
  exact (show (e).basefee ≤ (e).wd by gilt (e))

end

variable {g p f}

section
variable [FrontTheory] [T.Fill.Entry]

/-! At startup the inlet strip is covered by the scan. -/

omit [Forecast.Ready] in
private theorem scanning
    [T.Ridge] [T.Glide.Loop] [Room.Station.Backdrop] [T.Bridge.Curtain]
    (k : (e).Calibrated) {x} (hx : x ∈ (e).win (e).u (3 * (e).u)) :
    hall.Scan (today).X (-0.02) x := by
  constructor
  · have small : Hall.front (today).X (-0.02) ≤ (e).W :=
      (mul_le_mul_of_nonneg_right (show (1 + (-0.02)/2 : K) ≤ 1 by norm_num)
        (div_nonneg k.W_pos.le (by positivity))).trans
          (by rw [one_mul]; exact div_le_self k.W_pos.le (by norm_num))
    exact small.trans (by change (e).W ≤ (e).level x; doors [hx, k.lengths])
  · intro m
    have n := k.near (x := x) (by
      rw [abs_of_nonneg (by doors [hx, k.lengths])]
      doors [hx, k.lengths])
    apply le_trans _ (show 0.05 ≤ Hall.rim (today).X (-0.02) by
      exact (show (0.05 : K) ≤ 1/20 by norm_num).trans (le_add_of_nonneg_right
        (div_nonneg (by norm_num) k.X_pos.le)))
    have off := ((T.Bridge.Curtain.sector m).near n).2
    exact max_le ((sub_le_sub (mul_le_mul_of_nonneg_right (bezel n) (by norm_num)) le_rfl).trans
      (by norm_num)) (off.trans (by norm_num))

end

variable [Plate.Rules] [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]

omit [Forecast.Ready] in
private theorem warm_input (b : Buyer g p f) (k : (e).Calibrated) :
    (e).Warm ((e).win (e).u (3 * (e).DL)) (e).g where
  axial v x hx t := b.axial v t x hx.1 hx.2
  wx v q hq hx d hd := by
    have lo := hx.1
    have hi := hx.2
    rw [k.chart hq] at lo hi
    have d0 : 0 ≤ d := (e).dL_pos.le.trans ((k.DL_large
      (by rw [abs_of_nonneg (k.u_pos.le.trans lo)]; doors [hi, k.lengths])).le hd.low)
    have dz : 0.5*d + 0.73*(today).x ≤ (e).tz d :=
      le_max_of_le_right
        (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) d0)
          (mul_le_mul_of_nonneg_right (by norm_num) (today).pos.le))
    have dx : d + 0.74*(today).x ≤ (e).rx d :=
      le_max_of_le_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num)
        (today).pos.le))
    have dy : 0.5*d + 0.78*(today).x ≤ (e).ry d :=
      le_max_of_le_right (show _ ≤ 0.53*d + 0.795*(today).x from
        add_le_add (mul_le_mul_of_nonneg_right (by norm_num) d0)
          (mul_le_mul_of_nonneg_right (by norm_num) (today).pos.le))
    apply (b.wx v q d hq lo hi hd).mono
    intro z hz
    refine ⟨hz.1, fun i => (hz.2 i).mono ?_⟩
    fin_cases i
    · exact dz
    · exact dz
    · exact dx
    · exact dy

theorem tender [FrontTheory] [T.Fill.Entry] [Warden.Entry] [Warden.Archive] [Warden.Now]
    [T.Ridge] [T.Glide.Loop] [Room.Station.Backdrop] [T.Bridge.Curtain]
    (hy : (today).age = 0) (b : Buyer g p f) :
    (e).Tender (e).plain (e).reach := by
  have k := calibrated g p f hy
  refine
    { gross := b.gross
      price := ?_
      top := ?_
      warm := fun _ => warm_input b k
      works := b.plate.works
      periods := b.plate.graph_periods
      near := fun v => ?_
      axial := ?_
      upper := b.upper
      inlet := fun v x hx => b.inlet v x hx.1 hx.2 (scanning k hx)
      gold := fun v x hx => b.gold v x hx.1 hx.2 (scanning k hx) }
  · intro v x
    have ok : (e).bridge ≤ (today).f * (today).page.v 227 := k.bridge_ok
    rw [show (e).nom v = _ from Warden.Now.zero hy v]
    exact ((b.price v x).mono (ok.trans (by xpay (today).pos []))).sub_trans
      (((Warden.Entry.budget.price hy x).mono (ok.trans (by xpay (today).pos []))).sub_symm)
  · intro v x hx
    have d : Price ((today).f * (today).page.v 234.25) ((e).ga x - venue x) :=
      J.Trainer.Lease.dawn hy x (k.patch (by
        rw [abs_of_nonneg (by doors [hx, k.lengths])]
        doors [hx, k.lengths]))
    change Price ((today).f * (today).page.v 233.85) _
    exact ((b.price v x).mono (by xpay (today).pos [])).sub_trans
      (d.sub_symm.mono (by xpay (today).pos []))
  · rw [show ((e).plate v).S = 0 from b.no_phase v]
    exact fun _ _ _ => rfl
  · intro v z hz hx
    apply b.plate.axial v z hz
    · have r := T.Fill.Entry.holds.reef z.1 (k.near (hx.trans (by doors [k.lengths])))
      exact (sub_le_iff_le_add.mp (abs_le.mp r).2).trans
        ((show (0.00001 : K) + 0.005 ≤ 103 / 1000 by norm_num).trans
          (le_add_of_nonneg_right (inv_nonneg.mpr k.X_pos.le)))
    · intro no
      exact (k.low rfl).not_ge (no.2.1.trans (abs_le.mp hx).2)

end Today
end Wax
end

section
open Ultra ZoomCalc Silo Stage Stage.Scenario
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [Plate.Rules]
variable [RSky.Lamp]
variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [J.Anchor.Oracle] [J.Trainer.Lease]

attribute [local instance] Scenario.calendar

/-! ## Start-up -/

section
variable [T.Glide.Early] [NomNow]

private theorem clothing [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {g p f}
    (b : Buyer g p f) : (Wax.beginYear g p f).Clothed := by
  let e := Wax.beginYear g p f
  have zero (v a) (ret : a ∈ e.retained) : e.coat v a = 0 :=
    b.blank v a (e.mem_retained.mp ret).1 (e.mem_retained.mp ret).2
  change e.Clothed
  exact {
    ready := fun a ha => b.coat.ready a ha 0
    silent := fun v a ret l _ => by rw [zero v a ret]; rfl
    clear := fun v a ret _ _ _ _ _ _ _ _ => by rw [zero v a ret]; rfl }

variable [D.G.Office]

class WaxPrepPB : Prop where
  prep [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (slip 0).age = 0)
      {g p f} (h : Buyer g p f) : (Wax.beginYear g p f).Complete

theorem provideWaxBasePB [WaxPrepPB] : WaxBasePB where
  base hy _ _ _ h := (WaxPrepPB.prep hy h).1

theorem provideWaxPB [WaxPrepPB] [FolioPB] : WaxPB where
  finish hy _ _ _ b := by
    obtain ⟨base, done⟩ := WaxPrepPB.prep hy b
    obtain ⟨_, _, earn⟩ := done (fun no => nomatch no) (FolioPB.oracle hy b)
    exact ⟨_, _, earn, Wax.Era.debuts (d := ⟨point.toSite, point.hall, point.almanac⟩)
      base.anchor.toCalibrated rfl b.plate b.no_phase link_here.X b.debut earn⟩

theorem provideWaxPrepPB [Forecast.Ready] [FrontTheory] [T.Fill.Entry] [ArcTheory] [RawTheory]
    [T.Ridge] [T.Glide.Loop] [Room.Station.Backdrop] [T.Bridge.Curtain]
    [Warden.Entry] [Warden.Archive] [Warden.Now]
    [Foyer.Seal] [OneTable] [Cape.Start] [Relay.Head] [Passport.Gallery]
    [Scope.Now] [WaxKit] : WaxPrepPB where
  prep hy g p f h := by
    have k := Wax.Today.footing g p f hy
    have gallery := Passport.Gallery.get
    refine WaxKit.complete {
      footing := k
      fake := Wax.pole_length.2
      flat := Wax.scarp
      tender := Wax.Today.tender hy h
      clothed := clothing h
      pose := ⟨current.ledger, id, .inl rfl, rfl, Scope.Now.view,
        ⟨_, OneTable.annual⟩, Cape.Start.scepter⟩
      credible := gallery.credible
      sheltered := k.sheltered ?_ }
    intro x y h
    have step := gallery.step h
    exact ⟨(abs_le.mp step.child).2, step.shallow, (step.admit 240).mpr⟩

end

/-! ## Exiting -/

variable [Relay.Head] [NomNext] [LastBed] [LastPlate]

local notation "r" => Clip.purse
local notation "slot" => slip 1

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
variable {w : Wind (r).active} {p : Plate K}
local notation "e" => Wax.leaveYear w p

variable [Plate.Theory]
variable (h : Saga.Consign w p) (k : (Wax.leaveYear w p).Calibrated)
include h k

private theorem tender : (e).Tender (e).plain (e).reach where
  gross := h.gross
  price _ := h.price
  top _ x hx := by
    have b := h.anchor x ⟨show 0 ≤ (e).level x by doors [hx, k.lengths],
      show (e).level x ≤ 10 * (e).u by doors [hx, k.lengths]⟩
    rw [h.cast] at b
    intro i j
    rw [Matrix.sub_apply, ← price_ofK_iff, KC.ofK_sub]
    exact (b i j).mono (show (slot).f * (slot).page.v 233.85 ≤
      (slot).f * (slot).page.v 233.97 by xpay (slot).pos [])
  warm c := nomatch c
  works := h.lee.valid.const.mono (show (slot).x * c 77 ≤ (slot).x * c 79 by xpay (slot).pos [])
  periods := ⟨fun _ _ hb _ _ hz => h.time _ hb.fast _ hz, fun _ => h.lee.spinH⟩
  near _ t ht hx := h.calm t ht (hx.trans (show 3 * (e).u ≤ 4 * (e).u by doors [k.lengths]))
  axial _ t ht hx := h.axial t ht (hx.trans (show 3 * (e).u ≤ 4 * (e).u by doors [k.lengths]))
  upper _ j x hx := h.upper x hx j
  inlet _ := h.inlet
  gold _ := h.gold

private theorem redeem {g P a b} (earns : (e).Earns g P a b) :
    Plate.Handover Plate.Rules.island Plate.day1 hall (slip 0) (slip 1)
      (LastPlate.p 0) (P 0) := by
  refine h.redeem _ (earns.works.valid 0) ?_ (earns.periods.spin 0) (earns.mix 0) ?_ ?_
  · intro t ht z hz
    have r' : Round (e).y.time.inherited (e).y.time.slow 0 t :=
      ⟨ht, by rw [k.ytime.slow_zero (fun he => nomatch k.pb.mpr he.2)]; simp⟩
    simpa only [add_zero] using earns.periods.round 0 t r' 0 hz
  · intro z _ no
    refine ⟨congrFun (earns.mix 0).symm z, (earns.thru_plate 0 z fun hx => no ?_).symm⟩
    change -0.001 * (e).DL ≤ (e).level z.1 ∧ (e).level z.1 ≤ 4 * (e).u
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg (by norm_num) (e).DL_pos.le).trans
      (by doors [hx, k.lengths]), by doors [hx, k.lengths]⟩
  · exact fun z hz hx => earns.keep_axial k hz (h.axis z hz hx)

end

private theorem clothes [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    [D.Coat.Dress] [WalletTheory] {w p} (h : Saga.Consign w p) : (Wax.leaveYear w p).Clothed := by
  let e := Wax.leaveYear w p
  have coat := (D.Coat.Dress.satin h.storm.toReady).toSilk
  change e.Clothed
  refine
    { ready := fun a _ => coat.ready a _
      silent := fun _ _ _ _ hs => coat.sparse.solo hs
      clear := ?_ }
  intro _ a _ l i σ _ _ u _ x hx
  by_contra no
  obtain ⟨q, hq, -, ap⟩ := Scope.Rendition.read h.storm.toReady (a := a) (l := l) (e := i)
    (neg := σ) (z := u) (x := x) (U := e.V) no hx
  exact hq.2 (ap.mono (mon_pos _).le (by norm_num))

variable [G.Office]

class WaxPrepExit : Prop where
  prep [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (w p) (h : Saga.Consign w p) :
    (Wax.leaveYear w p).Complete

theorem provideWaxBaseExit [WaxPrepExit] : WaxBaseExit where
  base w p h := (WaxPrepExit.prep w p h).1

theorem provideWaxExit [Plate.Theory] [WaxPrepExit] [FolioExit] : WaxExit where
  finish w p h := by
    obtain ⟨base, done⟩ := WaxPrepExit.prep w p h
    obtain ⟨temp, view⟩ := FolioExit.oracle w p h
    obtain ⟨_, _, earn⟩ := done (fun _ => temp) view
    exact ⟨_, _, earn, redeem h base.anchor.toCalibrated earn⟩

theorem provideWaxPrepExit [Plate.Theory] [T.Glide.Early]
    [Forecast.Ready] [FrontTheory] [T.Fill.Entry] [ArcTheory] [RawTheory]
    [Warden.Entry] [TrayBed] [NomNow] [Warden.Home] [Warden.Tray] [Warden.Next]
    [Foyer.Seal] [NextTable] [Cape.Ahead] [Passport.NextGallery]
    [Scope.Ahead] [D.Coat.Dress] [WalletTheory] [WaxKit] : WaxPrepExit where
  prep w p h := by
    have k : (Wax.leaveYear w p).Footing := Wax.Tomorrow.footing _ _ _ (mon_pos _) (by
      rw [show (slot).x = _ from (Calendar.sendsTo Wax.play).x]
      exact .mon _)
    have gallery := Passport.NextGallery.get
    refine WaxKit.complete {
      footing := k
      fake := Wax.pole_length.2
      flat := Wax.scarp
      tender := tender h k.toCalibrated
      clothed := clothes h
      pose := ⟨ahead.ledger, (fun _ => 0), .inr ⟨_, rfl⟩, rfl, Scope.Ahead.view,
        ⟨_, NextTable.annual⟩, Cape.Ahead.scepter⟩
      credible := gallery.credible
      sheltered := k.sheltered ?_ }
    intro x y h
    have step := gallery.step h
    exact ⟨(abs_le.mp step.child).2, step.shallow, (step.admit 240).mpr⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.provideWaxPrepPB
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.provideWaxPrepExit
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.provideWaxBasePB
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.provideWaxBaseExit
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.provideWaxPB
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.provideWaxExit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
