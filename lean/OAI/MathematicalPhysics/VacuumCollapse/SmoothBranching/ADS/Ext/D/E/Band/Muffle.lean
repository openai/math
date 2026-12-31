module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Reserve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Authentic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnPacket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.UriClaim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowFlip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Removing a cohort to price a ray slot

ADS dann. This is the muffle estimate used for axial acquisition
at Step 0. We return to the joint-year arm to check the
initial prices at v(233.52).

On withdrawing one cohort we can switch to program admission with
fewer bookings. This is just a change of validations; no new chamber
solver is used. For the base slot, the relevant comparison is
instead with the fully warmed record, where no bookings have been
suppressed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Muffle
open ZoomCalc Engine Engine.Aurora Engine.Kiln Engine.Microwave Place

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-! ## Booking restriction -/

abbrev idle (j : Jar b) := Age.idle.showing j

def mute (j : Jar b) : Show j :=
  { idle j with
      program := { (idle j).program with
        book := fun c job => (idle j).program.book c job ∧ job.date.val ≠ 0 } }

section
variable {j : Jar b}

theorem idle_valid : (idle j).Valid :=
  (Age.idle_valid b).showing (f_pos b) j

theorem mute_valid : (mute j).Valid :=
  let g : (idle j).Sound := idle_valid.sound
  { timed := ⟨_, Age.idle_valid b, rfl, rfl, rfl, fun h => h.1⟩
    sound := { g with
      cellar := fun h => by cases h
      program := ⟨g.program.count, g.program.level, g.program.raw, g.program.pad,
        g.program.pulse, g.program.delay⟩ } }

variable {d : Date b.page} {F : Batch j.a} {i} (n : F.Night d) (ne : d.val ≠ 0)
include n ne

theorem mute_offers {w} (h : (idle j).Offers w (F i)) : (mute j).Offers w (F i) := by
  refine ⟨⟨?_, h.setUp.shape, h.setUp.lift⟩, ?_⟩
  · intro c r x nz
    refine { h.setUp.fit nz with booked := ⟨(h.setUp.fit nz).booked,?_⟩ }
    obtain ⟨p,e⟩ := (n (k := (c,r,x)) nz).1
    change r = _ at e
    rw [e]
    exact ne
  intro k nz
  have g := h.fare nz
  refine ⟨g.budget, ?_, ?_, g.bill, g.axial⟩
  · intro t σ hc
    cases hc
  · intro p s t
    exact ⟨(g.light s t).soft, (g.light s t).hard⟩

theorem mute_contract (h : (idle j).Contract (F i)) : (mute j).Contract (F i) :=
  ⟨mute_offers n ne h.call, h.sample⟩

end

/-! ## Seat consequences -/

theorem no_entry [Wire] {j : Jar b} (g : (mute j).Grammar)
    {d} {l : Ticket b.page} (hs : l.1.Single) (hz : l.1.point.node.date.val = 0) :
    ¬ (mute j).Admits d l := by
  intro h
  have ne : l.1 ≠ 0 := fun e => Wire.law.single_ne hs (e ▸ rfl)
  obtain ⟨c,job,y,h⟩ := h.entry ne
  apply h.slot.booked.2
  rw [← (g.single h hs).1]
  exact Nat.eq_zero_of_le_zero ((Fin.le_def.mp (Node.birth _)).trans hz.le)

variable [E.Size] [Socket]

section
variable {o : Office b} {y : Office.Seed b}

theorem seat_mute [Wire] (g : (mute o.toJar).Grammar)
    (h : (o.house (mute o.toJar) .warm).Has y) (d) {l : Ticket b.page}
    (hl : CartInt l) (hs : l.1.Single) (hz : l.1.point.node.date.val = 0) :
    seat (Function.uncurry y) d l = 0 :=
  Matrix.ext fun i j => by
    rw [seat_entry, Matrix.zero_apply]
    exact by_contra fun hn => no_entry g hs hz ((h i j).1.carries hl hn)

variable (hot : o.Hot) (cold : o.climate .warm = G.Wx.warm b.yr)
include hot cold

/-- Freeze ξ; under the warmer climate the scope through any level
allows even unbounded motion in Sky1. -/
theorem zero_test (h : (o.idle .warm).Has y) (ξ : K) :
    G.Wx.Test b.ann (G.Wx.warm b.yr)
      (fun a X => seat (Function.uncurry y) (o.ring a ξ X) 0) := by
  intro sc hs a p probe
  have pose : (idle o.toJar).ZoomPose sc (fun t => o.ring (a t) ξ (b.ann.pocketChart (p t))) :=
    ⟨_, _, _, probe, Arc.const ξ, fun _ _ => by change High _ (ξ-ξ); simp,
     fun _ _ => ⟨rfl,rfl,by simp [Jar.ring, IntK.zero]⟩⟩
  have sc : sc ∈ o.scopes (idle o.toJar) .warm := by
    rw [Office.scopes, ite_eq_left (by rfl), cold]
    exact hs
  intro i j
  simp only [seat_entry]
  exact hot.baseWage idle_valid Season.warm_valid (h i j) sc pose

omit [Request] [Design] [Forecast] hot cold [E.Size] [Socket] in
private theorem sky (a : Air) (c : K) :
    ![a 0, a 1 + c, a 2] = a + Pi.single 1 c ∧ ![a 0, a 1, a 2] = a := by
  constructor <;> ext i <;> fin_cases i <;> simp

theorem zero_axis [FourierTheory] [ArcTheory] (h : (o.idle .warm).Has y)
    (g : (idle o.toJar).Sturdy) {q} (cost : Price q y) (v : Shelter o.a)
    (a c θ) {X} (hx : X ∈ fund o.a) :
    seat (Function.uncurry y) (a + Pi.single 1 c, θ, X) 0 =
      seat (Function.uncurry y) (a, θ, X) 0 := by
  have u := (hot.room (l := .bare) idle_valid Season.warm_valid).full
  have pr := price_seat_global
    (UniformZ.matrix fun i j => u.width (h i j)).lifts (fun x => cost x.1 x.2)
  obtain ⟨p,hp,rfl⟩ := Door.exists_pocket v.regular (hx.2.2.tube v.regular)
  have z := zone_field (v.fund_zone hx)
  rw [Door.level_chart v.regular hp] at z
  let X := b.ann.pocketChart p
  have e := (zero_test hot cold h (θ + o.yaw a X)).axis (P := p)
    (G.Wx.warmRate_mem _ _ _) trivial ⟨⟨z,trivial⟩,le_rfl⟩
    (a 0) (a 2) (fun _ => pr _ _) (a 1 + c) (a 1)
  rw [(sky a c).1, (sky a c).2] at e

  have f : o.yaw (a + Pi.single 1 c) (b.ann.pocketChart p) = o.yaw a X :=
    (g.shift (a,θ,X) c).1
  unfold Jar.ring at e
  rwa [f, add_sub_cancel_right] at e

end

/-! ## Release of reserves -/

variable {i : G.Issue} {z : Slip} {o : Office (volume i)}
local notation "bk" => volume i

def tail (o : Office b) (s : Flame o.a) : Office.Seed b :=
  ∑ d ∈ Finset.univ.erase 0, ∑ i, o.seed (s.blank d i)

/-- A cohort reservation which can return to idle. -/
structure Lease (o : Office b) (s : Flame o.a) : Prop where
  good (d) : Batch.Good o.toJar (s.blank d) Age.idle
  offers (d i) {w} : b.blank ≤ w.x → (idle o.toJar).Offers w (s.blank d i)
  night (d) : Batch.Night (s.blank d) d

section
variable {s : Flame o.a}

omit [Socket] in
theorem drop
    (c : ∀ j, Price (thawed bk) (o.seed (s.blank 0 j))) :
    Price (thawed bk) (reserve o s - tail o s) := by
  unfold reserve tail
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), add_sub_cancel_right]
  exact Price.sum fun i _ => c i

variable [Charter] [World] (h : Office.Honest i z o) (v : Lease o s)
include h v

theorem Lease.wave (S : Finset (Date (volume i).page)) :
    (o.idle .warm).Wave (∑ d ∈ S, ∑ i, o.seed (s.blank d i)) :=
  let j := (h.hot.room (l := .full) idle_valid Season.warm_valid).full.stable
  .sum j fun d _ => .sum j fun i _ =>
    h.seed_wave idle_valid Season.warm_valid (v.good d i) (fun _ => v.offers d i le_rfl)

theorem Lease.muted :
    (o.house (mute o.toJar) .warm).Wave (tail o s) := by
  have j := (h.hot.room (l := .full) mute_valid Season.warm_valid).full.stable
  refine .sum j fun d hd => .sum j fun i _ => ?_
  have ne : d.val ≠ 0 := fun e => (Finset.mem_erase.mp hd).1 (Fin.ext e)
  exact h.seed_wave mute_valid Season.warm_valid (mute_contract (v.night d) ne (v.good d i))
    fun _ => mute_offers (v.night d) ne (v.offers d i le_rfl)

end

/-! ## Warm simulations -/

open Campaign

structure Stove (o : Office b) : Prop where
  admit {p : Show o.toJar} : p.Valid → p.Admission
  cold : o.climate .warm = G.Wx.warm b.yr
  lift : (o.idle .warm).space ≤ (AtCut o).space
  lit {p : Show o.toJar} : p.Valid → p.program.stage = .idle →
    (o.house p .warm).Lit (o.rig.furnace .full) .full

namespace Stove

variable [RawTheory]
variable (st : Stove o) (v : Plant i z o)
variable {bat : Bat i} {down} (c : bat.Charged z o.oracle.venue down)
include st v c

local notation "ff" => o.rig.furnace Ret.full

theorem bat_accepts {p : Show o.toJar} (hp : p.Valid) (idle : p.program.stage = .idle) :
    (o.house p .warm).Accepts ff .full bat.h := by
  constructor
  · intro m n
    apply (v.hot.soft hp Season.warm_valid (f := fun a x => bat.h a x m n)).mpr
    rw [Office.scopes, ite_eq_left idle, st.cold, volume_year, v.width]
    exact ⟨fun _ sc _ _ t => (c.h_test sc t).entry m n, c.h_fit.joint.entry m n⟩
  · intro a
    refine ⟨c.h_fit.symm a, ?_, (c.h_fit.price a).mono ?_⟩
    · change UniformZ o.oracle.w _
      rw [v.legacy.width]
      exact c.h_fit.joint.freeze a
    · exact (v.legacy.valid.floor_le .full).trans (v.terms.1.trans v.fees.fit)

theorem paid {p : Show o.toJar} (hp : p.Valid) (idle : p.program.stage = .idle)
    {u} (w : (o.house p .warm).Wave u) (cost : Price (blanked bk) u) :
    (o.house p .warm).Paid ff .full (bat.h,u) := by
  refine ⟨st.bat_accepts v c hp idle, w, cost.mono ?_⟩
  change o.oracle.floor .full + o.oracle.w ≤ _
  linarith only [v.legacy.valid.floor_le .full, v.legacy.valid.pos, v.terms.1, v.terms.2.1,
    v.fees.board.2.1]

theorem cut {u} (w : (o.idle .warm).Wave u) (cost : Price (blanked bk) u) :
    (AtCut o).Paid ff .full (bat.h,u) :=
  let f := st.paid v c idle_valid rfl w cost
  { metric := ⟨fun m n => st.lift _ (f.metric.1 m n), f.metric.2⟩
    wave := ⟨fun m n => st.lift _ (w.has m n), w.mean, w.sliced⟩
    price := f.price }

variable [BoilerTheory]

theorem quiet [Wire]
    {u} (w : (o.house (mute o.toJar) .warm).Wave u) (cost : Price (blanked bk) u)
    (d) {l : Label (volume i).page} (hl : CartInt l) (hs : l.1.Single)
    (hz : l.1.point.node.date.val = 0) :
    Seats (plate o (bat.h,u)) d l = 0 :=
  let f := st.paid v c mute_valid rfl w cost
  let lit := st.lit mute_valid rfl
  seat_mute (st.admit mute_valid).grammar
    (.add lit.full.stable f.metric.1 (lit.ticket f).graded.y.has)
    d hl hs hz

variable [ArcTheory] [FourierTheory]

theorem calm {u} (w : (o.idle .warm).Wave u) (cost : Price (blanked bk) u)
    (a k θ) {X} (hx : X ∈ fund o.a) :
    Seats (plate o (bat.h,u)) (a + Pi.single 1 k, θ, X) 0 =
      Seats (plate o (bat.h,u)) (a, θ, X) 0 := by
  have f := st.paid v c idle_valid rfl w cost
  have lit := st.lit idle_valid rfl
  let y := (plate o (bat.h,u)).2
  have h := zero_axis v.hot st.cold (y := y) (lit.ticket f).graded.y.has
    (st.admit idle_valid).sturdy (lit.price_y f) v.shelter a k θ hx
  have g := c.h_axis (volume_field _ (zone_field (v.shelter.fund_zone hx)))
    (a 0) (a 1 + k) (a 1) (a 2)
  rw [(sky a k).1, (sky a k).2] at g
  have e : Seats (plate o (bat.h,u)) =
      seat (fun z => bat.h z.1 z.2.2) + seat (Function.uncurry y) :=
    seat_add ..
  rw [e, Pi.add_apply, Pi.add_apply, h, Pi.add_apply, Pi.add_apply]
  apply congrArg₂ (·+·) _ rfl
  rw [seat_slice, seat_slice]
  exact congrArg (fun f => fourierCoeffZ f 0) (funext fun _ => g)

theorem simulations [Wire] [Charter] [World] {s}
    (h : Office.Honest i z o) (lease : Lease o s)
    (fee : ∀ j, Price (thawed bk) (o.seed (s.blank 0 j)))
    (id : o.Identity (reserve o s)) :
    Boarded.Simulations bat o (reserve o s) (tail o s) := by
  have d := drop fee
  have price : Price (blanked bk) (tail o s) := by
    simpa only [sub_sub_cancel] using id.price.sub (d.mono v.fees.board.2.2.1)
  exact {
    drop := d
    original := st.cut v c id.wave id.price
    reduced := st.cut v c (lease.wave h _) price
    warm := st.calm v c id.wave id.price
    clear := st.quiet v c (lease.muted h) price
  }

end Stove

/-! ## The full reserve as one reservation -/

def stars {a : Atlas b} (s : Flame a) : Kick a :=
  ∑ d, ∑ i, s.blank d i

structure Roster (o : Office b) (s : Flame o.a) : Prop extends Lease o s where
  price (d) : Price (b.flameLeaf d.val) (s.blank d)
  self (d) : Batch.Self (s.blank d)

abbrev starCost (b : Book) := b.f * b.page.v 233.5

section

omit [E.Size] [Socket] in
theorem starCost_le (b : Book) (j : ℕ) : starCost b ≤ b.flameLeaf j := by
  unfold Book.flameLeaf
  split
  · eprice [b.yr.pos]
  · refine (mul_le_mul_of_nonneg_left (Rung.seed_le _ j) (f_pos b).le).trans ?_
    unfold Book.leaf Book.pay Book.bill
    have : 0 ≤ 0.26 / (Rung.order : ℝ) := by positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ _ from le_add_of_nonneg_right this)
      (mul_nonneg (f_pos b).le (Rung.fee_pos _ j).le)

variable {o : Office b} {s : Flame o.a} (h : Roster o s)
include h
omit [Socket]

theorem Roster.stars_price : Price (starCost b) (stars s) :=
  Price.sum fun d _ => Price.sum fun i _ => (h.price d i).mono (starCost_le _ _)

theorem Roster.contract : (idle o.toJar).Contract (stars s) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero fun d _ =>
    Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => h.good d i

theorem Roster.pair : Kick.Pair (stars s) (stars s) := by
  intro c r x u j
  simp only [stars, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => h.self d i c r x u j

omit h in
theorem seed_stars (lin : IsLinearMap KC o.seed) : o.seed (stars s) = reserve o s := by
  change (IsLinearMap.mk' o.seed lin) (stars s) = _
  unfold stars
  simp only [map_sum]
  rfl

end

/-- Properties of ideal launches. -/
structure Display (o : Office b) (F : Kick o.a) : Prop where
  price {p} : Price p F → Price (p - 2 * (b.d * c 13.1)) (o.seed F)
  real : F.Pair F → ∀ a x i j, star (o.seed F a x i j) = o.seed F a x i j
  moving : b.Moving (o.seed F)
  clear : o.Clear (o.seed F)
  star {d l} : CartInt l → seat (Function.uncurry (o.seed F)) d l ≠ 0 → l.1 ≠ 0 ∧ l.2 = 0

structure Screen (o : Office b) : Prop where
  lin : IsLinearMap KC o.seed
  geometry : o.toJar.Geometry
  display {F} : (idle o.toJar).Contract F → Display o F

section
variable {o : Office b} {F} (d : Display o F)
variable [FourierTheory] (h : (o.idle .warm).Wave (o.seed F))
include h

omit [FourierTheory] in
private theorem mat :
    (idle o.toJar).canvas.HasMatrix (Function.uncurry (o.seed F)) :=
  fun i j => (h.has i j).1

include d

theorem Display.spectrum [IntegrationTheory] {a k} (hk : CartInt k)
    (ne : Clock.mode (o.seed F a) k ≠ 0) : eh k ≠ 0 ∧ gh k = 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  obtain ⟨θ,n⟩ := exists_seat_of_mode (a := a) (k := k) (mat h).regular.width.lifts hx
  obtain ⟨e,g,_⟩ := cartInt_decode.mp hk
  exact d.star (l := (eh k, gh k)) (cartInt_prod.mpr ⟨e,g⟩) n

theorem Display.spot (g : o.toJar.Geometry) (v : Shelter o.a) {a θ X}
    (ne : o.seed F a (θ,X) ≠ 0) :
    b.dial.Admit b.ann 650 X ∧ Price (2*b.d) (b.ann.level X) := by
  let f := Function.uncurry (o.seed F)
  let q := (a,θ,X)
  obtain ⟨l,hl,n⟩ : ∃ l, CartInt l ∧ seat f (slots q).1 l ≠ 0 := by
    by_contra! hg
    refine ne (show f q = 0 from ?_)
    have r : printFilm (seat f) = f := (mat h).regular.print_seat
    rw [← r, printFilm_slots, synthZ_congr hg, synthZ_zero]
  have adm : (idle o.toJar).Admits _ _ := (mat h).carries hl n
  obtain ⟨c,j,y,e⟩ := adm.entry (d.star hl n).1
  refine ⟨?_,?_⟩
  · have ad := (active_ap v g e.toActive _).mpr (Age.book_outer e.slot.booked)
    exact ad.mono b.yr.nextScale.Δ_pos.le (by norm_num)
  · obtain ⟨p,s,t⟩ := e.lit
    change _ = X at t
    rw [←t, v.shutter_level s]
    exact s.depth

end

section
variable {o : Office b} {s : Flame o.a}
variable (d : Screen o) (h : Roster o s)
include d h

theorem Screen.fee (i) :
    Price (thawed b) (o.seed (s.blank 0 i)) := by
  refine ((d.display (h.good _ i)).price (h.price 0 i)).mono ?_
  change _ ≤ b.flameLeaf 0 - _
  rw [Book.flameLeaf, ite_eq_left rfl]
  eprice [b.yr.pos]

theorem Screen.identity [FourierTheory] [IntegrationTheory]
    (w : (o.idle .warm).Wave (reserve o s)) (v : Shelter o.a) :
    o.Identity (reserve o s) := by
  rw [← seed_stars d.lin] at w ⊢
  have g := d.display h.contract
  exact {
    wave := w
    moving := g.moving
    real := fun a θ X => g.real h.pair a (θ,X)
    spectrum := g.spectrum w
    price := (g.price h.stars_price).mono (by eprice [b.yr.pos])
    spot := g.spot w d.geometry v
    clear := g.clear
  }

end

theorem Roster.identity [FourierTheory] [IntegrationTheory] [Charter] [World]
    (d : Screen o) (g : Office.Honest i z o)
    (v : Shelter o.a) {s} (h : Roster o s) :
    o.Identity (reserve o s) :=
  d.identity h (h.toLease.wave g _) v

end Muffle
end

/-! ## With a calibrated jar -/

namespace Plant
open ZoomCalc Engine Engine.Aurora Place

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket]

section
variable {b : Book} {o : Office b} (a : Authentic o.toJar o.vignette o.seed o.ehDock)
include a

theorem expands {e e' : Age} (h : e.Valid b) (r : Running b e')
    (m : e.Widens e') (st : e.stage = .late ∨ e'.stage = .cut) (τ) :
    o.space (e.showing o.toJar) τ ≤ (o.hearth e').space := by
  intro f hf
  refine ⟨(a.fanfare.widens h r.1 m).canvas hf.1 ?_, fun eq => (r.2 eq).elim⟩
  intro ne d l shut
  have z : e'.stage = .cut := st.resolve_left ne
  exact (shut (.inl (show e'.stage ≠ .late from by rw [z]; decide))).elim

theorem embers {e : Age} (r : Running b e) (st : e.stage = .cut) (τ) :
    (o.idle τ).space ≤ (o.hearth e).space :=
  expands a (Age.idle_valid b) r r.1.from_idle (.inr st) τ

theorem screen (clear : ∀ {F}, (Muffle.idle o.toJar).Contract F → o.Clear (o.seed F)) :
    Muffle.Screen o where
  lin := a.linear
  geometry := a.lens.geometry
  display c :=
    let d := a.debut Muffle.idle_valid c
    { price := d.price
      real := (a.assembles Muffle.idle_valid).pair c c
      moving := d.moving
      clear := clear c
      star := fun h n => by
        refine ⟨?_, d.idle rfl h n⟩
        obtain ⟨k,m,rfl,-⟩ := d.voice h n
        exact ((a.fanfare.grammar Muffle.idle_valid.sound).read m).ne }

theorem stove [VentTheory] (hot : o.Hot) (cold : o.climate .warm = G.Wx.warm b.yr) :
    Muffle.Stove o where
  admit m := a.admission m.sound
  cold := cold
  lift := embers a opening_cut rfl _
  lit m eq := hot.sound.lit
    (hot.place m Season.warm_valid (fun _ => by rw [eq]; decide))

end

open Elastic Elastic.Symbol G.Head

variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable {i : G.Issue} {z : Slip} {o : Office (volume i)}

theorem setup (g : Guide i z o.oracle o.toJar)
    (a : Authentic o.toJar o.vignette o.seed o.ehDock) (hot : o.Hot) :
    Plant i z o where
  legacy := g.legacy
  page := g.page
  x := g.x
  width := g.width
  lam := g.ready.lam
  vacuum := g.vac
  shelter := by
    obtain ⟨_, -, w⟩ := g.sprite
    exact ⟨w.toFieldOK, g.ready.width, g.ready.regular⟩
  hot := hot
  widens h m r st := expands a h.1 r m st _

end Plant

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
