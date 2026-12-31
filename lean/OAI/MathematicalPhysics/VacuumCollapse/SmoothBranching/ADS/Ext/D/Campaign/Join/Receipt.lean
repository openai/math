module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join.Signature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CampaignEraseLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Serve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax.Warmth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick

/-!
# Joining with the prepaid year

Start with the rollover inputs. There are first two stages of
comparison:

* what was prepaid (the peeled half, at a cheap width) against a
  common reference metric used for shell reading;
* horizontal erasure fees. We'll set up the lease-calculus for
  these in a small number of places. Later we'll use this to
  compare the peeled half's fees with the extra-wave chamber
  calculations.

We obtain all contributions from the peeled half that go into the
optical tuning, including the geometry (lattice and wrap to make the
oscillatory correction). Then assuming the chamber programs, we can
do all the erasure comparisons, and we get a tuned plate and jet
targets prepared to start the chamber solves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc Plate Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar

theorem final_cadence [Forecast.Ready] :
    Cadence.Refine today.time layout.mz .entered .merged where
  project _ := rfl
  back {a} h := by
    refine ⟨h.spin, ?_⟩
    change Round today.time.inherited today.time.slow (a 2) (a 0)
    rw [h.round.1]
    let tr := Calendar.train Calendar.today
    exact .via_common tr.merged_pos tr.inherited_merged tr.slow_div h.round.2

variable {X : KV 4}

open Erase

/-! ### Places to spend erasure coupons

* The bottom curtain (floor). Off an aperture.
* The shoulder (1.9 up). Wall, whole exterior or off an aperture.
* The high road (10 up). Wall, whole exterior.

Price inputs come in just two kinds: equality on a set, or agreement
to price `cash`.
-/

abbrev shoulder := Scope.above layout.ann (1.9e-6 * dial.W)
abbrev road := Scope.above layout.ann (1e-5 * dial.W)
abbrev curtain : Region := {X | X ∈ domain ∧ ¬ ap 970 X}
abbrev landing := Bat.belt plans (1.9e-6 * dial.W)

theorem road_shoulder : road ⊆ shoulder := fun _ x => by depths [x]

theorem landing_active : landing ⊆ active := fun _ x => by depths [x]
theorem landing_zone : landing ⊆ zone := fun _ x => domain_zone (active_domain (landing_active x))
theorem above_landing : above ⊆ landing := fun _ x => by depths [x]

theorem shallow (x : X ∉ shoulder) : Fuzzy (level X) (1.9e-6 * dial.W) := by
  depths [show ¬ Fuzzy _ _ from x]

theorem rise_shallow (x : X ∉ shoulder) : rise X = 0 := rise_zero (by depths [shallow x])
theorem rise_road (x : X ∈ road) : rise X = 1 := rise_one (by depths [x])

theorem reserved (x : X ∈ shoulder) (z : X ∈ zone) (a : ¬ ap 980 X) : X ∈ reservation := by
  unfold reservation
  rw [dial_days]
  exact ⟨by depths [x], by depths [le_abs_self (level X), z], a⟩

theorem earned (x : X ∈ landing) : X ∈ threshold := by
  unfold threshold
  rw [dial_days]
  exact landing_active x

abbrev off (U : Region) (j : K) : Region := {X | X ∈ U ∧ ¬ ap j X}

/-- A coupon with a specified set obligation. This set only needs to be
a superset of some lease site we're eligible for (containing this point).
-/
def Coupon (X : KV 4) (m n : Chair) (U : Region) (q : ℝ) : Prop :=
  ∃ (s : Station) (V : Region) (f : Fee), X ∈ V ∧ V ⊆ U ∧ Here layout.ann dial s V ∧
    s.compat f m n ∧ q ≤ f.amount aheadDay.year

namespace Coupon

variable {m n : Chair} {s : Station} {t : Terrace} {a : Aisle} {U : Region}

theorem ward (h : Here layout.ann dial s U) (x : X ∈ U) (l : s.compat .ward m n) :
    Coupon X m n U reward :=
  ⟨_, _, _, x, subset_rfl, h, l, by change reward ≤ 100 * aheadDay.year.P 2; fare⟩

theorem entire (m : Chair) (X) : Coupon X m m Set.univ reward :=
  ward .whole (Set.mem_univ X) (Station.compat_whole.mpr rfl)

private theorem step_bound : Terrace.Bound .wall dial (1.9e-6 * dial.W) := by
  constructor <;> depths []

theorem step (x : X ∈ shoulder) (l : (Station.band .wall .radial).compat .ward m n) :
    Coupon X m n shoulder reward :=
  ward (.above step_bound) x l

theorem peak (x : X ∈ road) (l : (Station.band .wall .radial).compat .ward m n) :
    Coupon X m n road reward :=
  ward (.above (by constructor <;> depths [])) x l

/-- Admissible radial span. -/
def Span (t : Terrace) (U : Region) : Prop :=
  ∀ {a : Aisle} {j : K}, a.Bound j →
    Here layout.ann dial (.band t a) (off U j)

theorem on_domain : Span .floor domain :=
  fun hj => .shady (by constructor <;> depths []) hj

theorem on_landing : Span .wall landing :=
  fun hj => .shady step_bound hj

variable {j : K}

theorem edge (h : Span t U) (x : X ∈ off U j) (hj : 350 ≤ j ∧ j ≤ 980)
    (l : (Station.band t .edge).compat .ward m n) :
    Coupon X m n (off U j) reward :=
  ward (h (a := .edge) hj) x l

theorem blind (h : Span t U) (x : X ∈ off U j) (hj : 350 ≤ j ∧ j ≤ 590)
    (l : (Station.band t .blind).compat .ward m n) :
    Coupon X m n (off U j) reward :=
  ward (h (a := .blind) hj) x l

theorem full_price (h : Span t U) (x : X ∈ off U j) (hj : 390 ≤ j)
    (lit : Coupon X m n (off U j) reward)
    (dark : (Station.band t .dark).compat .royal m n) :
    Coupon X m n (off U j) (rate X) := by
  unfold rate
  split
  · exact lit
  case isFalse d =>
    refine ⟨_, off U 390, _, ⟨x.1, d⟩, ?_, ?_, dark, ?_⟩
    · exact fun Y y => ⟨y.1, excludes y.2 hj⟩
    · exact h (by constructor <;> norm_num)
    · change _ ≤ 100 * aheadDay.year.P 31
      fare

theorem side_price (h : Span t U) (x : X ∈ off U 580)
    (lit : (Station.band t .blind).compat .ward m n)
    (dark : (Station.band t .dark).compat .royal m n) :
    Coupon X m n (off U 580) (rate X) :=
  full_price h x (by norm_num) (blind h x (by norm_num) lit) dark

end Coupon

/-- Pointwise prices available from a coupon. -/
structure Bought (X : KV 4) (Ω : Avg.Port) (q : ℝ) (F : MF) (H : OH) (F' : MF) (H' : OH) :
    Prop where
  vac : Price q (F X - F' X)
  ham (p) : (X,p) ∈ Ω → Price q ((H (X,p)).re - (H' (X,p)).re)

section
omit [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]

variable {Ω : Avg.Port} {F F' : MF} {H H' : OH} {q : ℝ}

theorem Bought.transfer (b : Bought X Ω q F H F' H') {p} (hp : p ≤ q) (h : Price p (F' X)) :
    Price p (F X) := by
  simpa only [sub_add_cancel] using (b.vac.mono hp).add h

theorem Bought.close (b : Bought X fullBand q F H F' H') :
    Close X q (fun z => (H z).re) (fun z => (H' z).re) :=
  fun p hp => b.ham p hp

end

variable [Cast] [RSky.Lamp] [NomNow] [NomNext] [Geo.Widget] [Relay.Press] [T.Disk.Engine]
  [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [Hand]

namespace Coupon

variable [MixBed] [G.Office] [Radios] [Lease]
  {r : Token} {v : K} {m n : Chair} {U : Region} {q p : ℝ}
  {g g' F F' : MF} {H H' : OH}

theorem spend (a : Seat r v m g F H) (b : Seat r v n g' F' H')
    (c : Coupon X m n U q)
    {d} (agree : ∀ Y ∈ U, Price d (g Y - g' Y))
    (fee : p ≤ q ∧ p ≤ d - debit aheadDay.year) :
    Bought X (scope m n) p F H F' H' := by
  obtain ⟨s, V, f, x, sub, here, compat, amount⟩ := c
  rw [← dial_days] at here
  have gains := Lease.compare here compat a b (fun Y y => agree Y (sub y))
  have le := le_min (fee.1.trans amount) fee.2
  exact ⟨(gains.vac X x).mono le, fun ξ h => by
    rw [← KC.sub_re]
    exact ((gains.opt _ ⟨h,x⟩).mono le).re⟩

theorem buy (a : Seat r v m g F H) (b : Seat r v n g' F' H')
    (c : Coupon X m n U q) (same : ∀ Y ∈ U, g Y = g' Y) :
    Bought X (scope m n) q F H F' H' :=
  spend a b c (d := q + debit aheadDay.year)
    (fun Y y => by rw [same Y y, sub_self]; exact .zero)
    ⟨le_rfl, by simp⟩

theorem low_buy (a : Seat r v m g F H) (b : Seat r v n g' F' H')
    (c : Coupon X m n U reward) (near : ∀ Y ∈ U, Price cash (g Y - g' Y)) :
    Bought X (scope m n) low F H F' H' :=
  spend a b c near (by fare)

end Coupon

/-! ### The two rollover quotes

Rebasing a quote. This doesn't change its reading on the band.
-/

variable [Foyer.Seal]

omit [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
  [Desk] [Desk.Compact] [Scenario] [Cast] [RSky.Lamp] [NomNow] [NomNext] [Hand] in
theorem quote_reel {b : Bundle} {ν e z} (q : b.Quote ν e z) :
    Reel (Bundle.width b.year) (Bundle.wage z) b.g b.Hre where
  toFilm := q.film
  dil v := by
    rintro ⟨X,p⟩ hp a ha
    change (b.H v (X, a • p)).re = a ^ 2 * (b.H v (X,p)).re
    rw [q.euler v X p a hp ha, ← KC.ofK_pow, KC.mul_re]
    simp [-KC.ofK_pow]

variable [TrayBed] [Warden.Next] [MixBed] [LastBed] [LastPlate] [Relay.Loom] [Part]

abbrev front := aheadDay.x * c 170

theorem front_lens {g} (p : Primer 0 g) :
    Lens front aheadDay.year.tol base ((blank 0 g).Hre 0) :=
  (((quote_reel p.award).lens 0).mono (w' := front) (r' := aheadDay.year.tol)
    (by fare) (by fare) (by fare)).replace base_healthy (base_width (by fare)) p.price

theorem half_reel {g} (p : Cheap g) : Reel soft grant ground (half g).Hre := by
  refine ((quote_reel p.award).mono (w' := soft) (r' := grant)
    (by fare) (by fare) (by fare)).replace ground_paid.healthy ?_
      (fun v X => (p.close v X).mono (by fare))
  exact ⟨ground_paid.width.lifts,
    fun z => (ground_paid.width.hol z).mono (disc_anti (by fare))⟩

section
variable [ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory] {z : Pt K}

theorem front_read {g} (p : Primer 0 g) (hz : z ∈ band) :
    ((blank 0 g).prize 0).graph z = sound ((blank 0 g).Hre 0) z :=
  ((quote_reel p.award).lens 0).eq_read (front_lens p) hz
    ((p.price z.1).high (by fare))

theorem half_read {g} (p : Cheap g) (hz : z ∈ band) :
    ((half g).prize 0).graph z = sound ((half g).Hre 0) z :=
  ((quote_reel p.award).lens 0).eq_read ((half_reel p).lens 0) hz
    ((p.close 0 z.1).high (by fare))

end

/-! ### The recovered quote and its earnings -/

section
omit [TrayBed] [Warden.Next]

theorem half_like {g v v' t θ} (p : Cheap g) (d : Prism.Deck group g) (j : group.Jump v v' t θ) :
    Peel.Like4 t θ ((half g).Hre v) ((half g).Hre v') := by
  have move : (half g).Move id today.time v v' t θ :=
    ⟨j.round, j.axial, fun X _ => d j X,
     fun i h => (Finset.notMem_empty i h).elim⟩
  exact fun z hz => congrArg KC.re ((p.award.sync move).ham z.1 z.2 hz)

theorem earned_rate (v) (x : X ∈ landing) :
    (dividend.prize v).Fits layout (layout.eta + 1 / today.X) (rate X) (LastPlate.p v) X := by
  unfold rate
  split
  · exact Part.earn.high v X (earned x)
  case isFalse a =>
    refine Part.earn.clear v X (earned x) ?_
    rw [dial_days]; exact a

theorem earned_vac (v) (x : X ∈ landing) : Price (rate X) (dividend.E v X) :=
  (earned_rate v x).1

theorem last_same (v) (x : X ∈ shoulder) (z : X ∈ zone) (a : ¬ ap 980 X) :
    LastBed.g v X = MixBed.g v X :=
  Part.earn.same v X (reserved x z a)

theorem last_cash (v X) :
    Price cash (LastBed.g v X - MixBed.g v X) :=
  (Part.last.price v X).mono (by fare)

end

def wrap : KV 4 → KV 4 := Classical.epsilon (Passport.Wraps current)

variable (R L S : FullFn K)

/-- Set the recovered half and the three chamber Hamiltonians. -/
def setup : Tune where
  cold := (half MixBed.g).Hre
  hot := dividend.Hre
  old := LastPlate.p
  reel := R
  live := L
  flank := S
  map := wrap

theorem setup_inherited [ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory] [FrontTheory] :
    (setup R L S).Inherited where
  currency := { Part.earn.currency with works := Part.earn.currency.works.mono (by fare) }
  tiny v {z} hz x := (Part.earn.paid v z hz (by rw [dial_days]; exact x)).mono (by fare)
  rest {z} hz x a := Part.earn.zero 0 z (band_subset_slit hz)
    (reserved (above_landing x).1 (above_zone x) a)
  axis := Part.earn.axial 0
  fit {z} hz x := by
    change Price _ ((LastPlate.p 0).target z - sound (dividend.Hre 0) z)
    rw [← half_read .last hz.band]
    exact (earned_rate _ (above_landing x)).2 z.2 hz.unit hz.cone

/-! ### The lattice and wrapping geometry of the tuning site -/

variable [Passport.Still]

omit [TrayBed] [Warden.Next] [Part] [Foyer.Seal] in
theorem setup_site [Relay.Head] [Passport.Cover] (s : Shutters) : (setup R L S).stamp.Site := by
  let w := (setup R L S).stamp.room
  have g := Passport.Cover.get.group
  have k : Passport.Wraps current wrap := Classical.epsilon_spec Passport.Cover.get.wrap
  have le : Passport.mapWidth current ≤ w := by fare
  have le' := neg_le_neg le
  have reg {X : KV 4} (h : marker X ≠ 0) :=
    k.regular X (.inr (.inl (domain_pos (above_domain (ring_above (mark_ring s h))))))

  refine
    { group := ⟨g.fast_pos, g.fast.mono le', g.slow.mono le',
        g.mz_pos, g.mz.mono le', g.mz_int⟩
      map := ⟨k.width.lifts, fun X => (k.width.hol X).mono (disc_anti le)⟩
      jacobian := ?_
      det := fun h => (reg h).1
      inverse := fun h => (reg h).2.mono le'
      deck := ?_ }
  · intro X i j
    refine ((k.fee X (Pi.single j 1) ?_).mono le') i
    intro l
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  · intro _ _ t θ jump X
    have e : ![t,0,0,0] = Pi.single 0 t := by ext i; fin_cases i <;> simp
    rw [← e]
    exact k.shift jump.axial X

/-! ### Cheap agreement -/

open Coupon

variable [Warden.Mix] [PassPlate] [TrayCoat] [Bowl.Serve]
  [G.Office] [Radios] [Lease]

theorem setup_cheap : (setup R L S).Cheap where
  cold := half_reel .mix
  hot := half_reel .last
  before := half_like .mix (gross_deck Warden.Mix.paid.toGross)
  after := half_like .last (gross_deck Bowl.Serve.gross)
  near v X p hp := by
    change Price _ ((dividend.H v _).re - ((half MixBed.g).H v _).re)
    rw [← KC.sub_re]
    exact (Lease.high .last .mix v (X,p) hp).re.mono (by fare)
  agree {X} x a := by
    have y : X ∈ off landing 980 := ⟨above_landing x, a⟩
    refine Bought.close (buy (r := counter) (v := 0) (.paid .last) (.paid .mix)
      (full_price on_landing y (by norm_num) (edge on_landing y (by norm_num) rfl) rfl)
      (fun Y h => ?_))
    exact congrArg (Matrix.map · KC.ofK) (last_same 0 h.1.1 (landing_zone h.1) h.2)

variable [Relay.Head] [Passport.Cover] [ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory]
  [FrontTheory] [Forecast.Ready]

theorem setup_ready (s : Shutters) (f : (setup R L S).Fees) : (setup R L S).Ready :=
  ⟨s, final_cadence, setup_site _ _ _ s, setup_cheap .., setup_inherited .., f⟩

end

open ZoomCalc Plate Stage Silo Erase Coupon

variable [Zoom]

/-- A gauge for the chamber calculation. -/
abbrev Gauge := Sky → MF

theorem rest_eq (v) : Sky.rest v = eras v := by
  ext i; fin_cases i <;> simp [eras, Sky.rest]

theorem turn_rest (g : Wax.Bed) (v) : turnBed g (.rest v) = Call.tint (g v) :=
  turnBed_rest g v

theorem dyed_price {A B : Matrix (Fin 4) (Fin 4) K} {q}
    (h : Price q (A - B)) : Price q (A.map KC.ofK - B.map KC.ofK) := by
  intro i j
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← KC.ofK_sub]
  exact (h i j).ofK

/-! ## Chamber session

We assume here the actual chamber programs (for the idle GE engine
and its side variants) run and lend receipts. The gauges are

* `h`, warm. This is an axial solution before the charged discrepancy.
* `finale`, the peeled half.
* `g`, a splice between them.

We calculate the fees that they can settle against each other.
-/

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]
variable [Cast] [Hand] [NomNext] [MixBed] [LastBed] [Radios]

abbrev finale : Gauge := turnBed LastBed.g

structure Session where
  down : roof
  anchor : Cloth K
  start : Wax.Bed
  eff : Gauge → Gauge
  ham : Gauge → Sky → OH
  blade : Gauge → Bat.Goal plans

abbrev flankVac (f : Gauge) (a : Sky) := Radios.setback a (f a)
abbrev flankHam (f : Gauge) (a : Sky) := Radios.dawn a (f a)

namespace Session

variable (s : Session)

abbrev h := turnBed s.start

def g : Gauge := fun a X => dye (rise X) (s.h a X) (finale a X)

abbrev line (f : Gauge) : Sketch := fun a z => (s.ham f a z).re

abbrev Sealed : Prop :=
  Wax.Sealed layout today aheadDay ground MixBed.g s.anchor s.start
    (s.eff s.h) (flankVac s.h)

variable {s} {X : KV 4}

omit [NomNext] [MixBed] [Radios] in
theorem g_road (x : X ∈ road) (s : Session) (a) : s.g a X = finale a X := by
  rw [g, rise_road x, dye_one]

omit [NomNext] [MixBed] [Radios] in
theorem g_shallow (x : X ∉ shoulder) (s : Session) (a) : s.g a X = s.h a X := by
  rw [g, rise_shallow x, dye_zero]

namespace Sealed

variable (k : s.Sealed)
include k

omit [LastBed] in
theorem h_shoulder (x : X ∈ shoulder) (v) :
    s.h (.rest v) X = Call.tint (MixBed.g v) X := by
  rw [h, turn_rest]
  exact congrArg (Matrix.map · KC.ofK) (k.mix v X (.inl (by depths [x])))

theorem g_near (x : Fuzzy |level X| (10 * dial.Ldiam)) (v) :
    Price (today.f * today.page.v 233.44) (s.g (.rest v) X - (s.anchor X).map KC.ofK) := by
  have off : X ∉ shoulder := by
    show ¬ Fuzzy _ _
    depths [x, le_abs_self (level X)]
  rw [g_shallow off, h, turn_rest]
  exact dyed_price (k.near v X (by depths [x]))

end Sealed

variable [RSky.Lamp] [NomNow] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [E.Size] [G.Maker] [Foyer.Seal] [LastPlate] [Relay.Loom]

namespace Sealed

variable (k : s.Sealed) [Part]
include k

theorem g_equal (z : X ∈ zone) (a : ¬ ap 980 X) (v) :
    s.g (.rest v) X = s.h (.rest v) X := by
  by_cases x : X ∈ shoulder
  · rw [g, finale, turn_rest, k.h_shoulder x]
    have eq := congrArg (Matrix.map · KC.ofK) (last_same v x z a)
    rw [show Call.tint (LastBed.g v) X = Call.tint (MixBed.g v) X from eq, dye_same]
  · exact g_shallow x s _

theorem g_curtain (x : X ∈ curtain) (v) : s.g (.rest v) X = s.h (.rest v) X :=
  k.g_equal (domain_zone x.1) (excludes x.2 (by norm_num)) v

theorem g_matches (x : X ∈ landing) (a : ¬ ap 980 X) (v) :
    s.g (.rest v) X = finale (.rest v) X := by
  rw [k.g_equal (landing_zone x) a, k.h_shoulder x.1, finale, turn_rest]
  exact congrArg (Matrix.map · KC.ofK) (last_same v x.1 (landing_zone x) a).symm

variable [Warden.Entry] [Warden.RepairTheory]

theorem g_price (v X) : Price cash (s.g (.rest v) X - s.h (.rest v) X) := by
  by_cases x : X ∈ shoulder
  · rw [g, finale, turn_rest, k.h_shoulder x]
    exact dye_near (rise_tap.price _) (by rw [sub_self]; exact .zero)
      (dyed_price (last_cash v X))
  · rw [g_shallow x, sub_self]; exact .zero

theorem g_cash (x : X ∈ shoulder) (v) :
    Price cash (s.g (.rest v) X - finale (.rest v) X) := by
  apply (k.g_price v X).sub_trans
  rw [k.h_shoulder x, finale, turn_rest, ← neg_sub]
  exact (dyed_price (last_cash v X)).neg

end Sealed

variable (s)

def tune := setup (s.line s.h 0) (s.line finale 0) (Lside s.h)

def choir : Choir where
  t := s.tune
  d := s.down
  venue := Radios.main.venue
  h := s.h
  g := s.g
  reel := s.line s.h
  live := s.line finale
  current := s.line s.g
  vac := s.eff s.g
  J := s.blade s.g

/-! ### Receipts about the chamber programs -/

open E

variable [G.Office] (token : K → Token)

abbrev Eligible (f : Gauge) := ∀ a, Radios.main.Ready .full a (f a)

structure Recorded (f : Gauge) : Prop where
  paid (v) : PaidFare (token v) v (f (.rest v)) (s.eff f (.rest v)) (s.ham f (.rest v))
  lens : Lens tight grant base (s.line f 0)
  mark : Mark s.down (s.line f)
  shift (r : Sky) : r 2 = 0 → ∀ a, s.eff f (r+a) = r.turn.pull (s.eff f a)
  actual (a) : ∀ u ∈ track, s.blade f a u = jet (s.line f a) u

structure Ready : Prop where
  sealed : s.Sealed
  shutters : Shutters
  weather : Weather s.down
  dry : Dry s.down Radios.main.venue s.h s.g
  omega (X p) : Ark.Plain today p → (X,p) ∈ Radios.main.Ω
  eligible_h : Eligible s.h
  eligible_g : Eligible s.g
  peace : Tune.Peace (s.line s.h 0)
  flank : Tune.Peace (Lside s.h)
  side : Lens tight grant base (Lside s.g)
  record_h : s.Recorded token s.h
  record_finale : s.Recorded token finale
  record_g : s.Recorded token s.g
  axis : Axis (s.line s.h)

variable {s token} {f : Gauge}

omit [Foyer.Seal] [LastPlate] [Relay.Loom] [LastBed] in
theorem Recorded.idle (h : s.Recorded token f) (v) :
    Seat (token v) v .idle (f (.rest v)) (s.eff f (.rest v)) (s.ham f (.rest v)) :=
  .idle (h.paid v)

omit [Foyer.Seal] [LastPlate] [Relay.Loom] [LastBed] in
theorem Eligible.side (h : Eligible f) (v) {r} :
    Seat r v .side (f (.rest v)) (flankVac f (.rest v)) (flankHam f (.rest v)) := by
  rw [rest_eq]
  exact .side (h _)

namespace Ready

variable (h : s.Ready token) [Lease] [Part]
include h

theorem finale_paid (x : X ∈ shoulder) (v) :
    Bought X fullBand reward (s.eff finale (.rest v)) (s.ham finale (.rest v))
      (dividend.E v) (dividend.H v) :=
  buy (h.record_finale.idle v) (.paid .last) (step x rfl)
    (fun _ _ => by rw [finale, turn_rest])

theorem fees : s.tune.Fees where
  reel := h.peace
  live := h.record_finale.lens
  flank := h.flank
  rim {X} x a := by
    have b := buy (h.record_h.idle 0) (h.eligible_h.side 0)
      (blind on_domain (show X ∈ off domain 581 from ⟨x, a⟩) (by norm_num) rfl)
      (fun _ _ => rfl)
    rw [Sky.rest_zero] at b
    exact b.close
  reel_fee x := by
    have b := buy (h.record_h.idle 0) (.paid .mix) (step (above_landing x).1 rfl)
      (fun _ y => h.sealed.h_shoulder y 0)
    rw [Sky.rest_zero] at b
    exact b.close
  live_fee x := by
    have b := h.finale_paid (above_landing x).1 0
    rw [Sky.rest_zero] at b
    exact b.close
  flank_fee x a := by
    have b := buy (r := counter) (h.eligible_h.side 0) (.paid .mix)
      (side_price on_landing ⟨above_landing x, a⟩ rfl rfl)
      (fun _ y => h.sealed.h_shoulder y.1.1 0)
    rw [Sky.rest_zero] at b
    exact b.close

/-! ### The three-way comparison on the main chamber -/

theorem faces_of (x : X ∈ domain) {q b : ℝ} (le : q ≤ b ∧ q ≤ reward)
    (lh : X ∉ road → ∀ v, Bought X Radios.main.Ω b
      (s.eff s.g (.rest v)) (s.ham s.g (.rest v)) (s.eff s.h (.rest v)) (s.ham s.h (.rest v)))
    (rh : X ∈ landing → ∀ v, Bought X Radios.main.Ω b
      (s.eff s.g (.rest v)) (s.ham s.g (.rest v))
      (s.eff finale (.rest v)) (s.ham finale (.rest v)))
    (solution : Wax.wedge layout today X → X ∉ road →
      ∀ a, Price q (s.eff s.h a X)) :
    Faces (s.line s.h) (s.line finale) (s.line s.g) (s.eff s.g) X q where
  left ne v p hp := by
    rw [← neg_sub]
    exact ((lh (fun r => ne (rise_road r)) v).ham p (h.omega _ p hp)).neg.mono le.1
  right ne v p hp := by
    have y : X ∈ shoulder := by_contra fun f => ne (rise_shallow f)
    rw [← neg_sub]
    exact ((rh ⟨y, x.2⟩ v).ham p (h.omega _ p hp)).neg.mono le.1
  pay v := by
    by_cases y : X ∈ shoulder
    · have z : X ∈ landing := ⟨y, x.2⟩
      exact (rh z v).transfer le.1 ((h.finale_paid y v).transfer le.2
        ((earned_vac v z).mono (le.2.trans (reward_rate X))))
    · have z : X ∉ road := fun r => y (road_shoulder r)
      exact (lh z v).transfer le.1 (solution ⟨x.1, by depths [shallow y]⟩ z _)

theorem faces_low [Warden.Entry] [Warden.RepairTheory] (x : X ∈ domain) :
    Faces (s.line s.h) (s.line finale) (s.line s.g) (s.eff s.g) X low :=
  h.faces_of x ⟨le_rfl, by fare⟩
    (fun _ v => low_buy (h.record_g.idle v) (h.record_h.idle v) (entire _ _)
      (fun Y _ => h.sealed.g_price v Y))
    (fun l v => low_buy (h.record_g.idle v) (h.record_finale.idle v) (step l.1 rfl)
      (fun _ y => h.sealed.g_cash y v))
    (fun w _ a => (h.sealed.main a X w).mono (by fare))

theorem faces_high (x : X ∈ hold) :
    Faces (s.line s.h) (s.line finale) (s.line s.g) (s.eff s.g) X high := by
  refine h.faces_of x.1.1 (b := reward) (by fare) ?_ ?_ ?_
  · intro f v
    have c : X ∈ off domain 970 := ⟨x.1.1, x.2.resolve_left f⟩
    exact buy (h.record_g.idle v) (h.record_h.idle v)
      (edge on_domain c (by norm_num) rfl) (fun _ y => h.sealed.g_curtain y v)
  · intro l v
    rcases x.2 with r|a
    · exact buy (h.record_g.idle v) (h.record_finale.idle v)
        (peak r rfl) (fun _ y => g_road y s _)
    · have c : X ∈ off landing 980 := ⟨l, excludes a (by norm_num)⟩
      exact buy (h.record_g.idle v) (h.record_finale.idle v)
        (edge on_landing c (by norm_num) rfl) (fun _ y => h.sealed.g_matches y.1 y.2 v)
  · exact fun w f a => (h.sealed.rim a X w (x.2.resolve_left f)).mono (by fare)

/-! ### Banking the side fees -/

theorem flank_paid (x : X ∈ Join.side) (v) :
    Bought X fullBand (rate X) (flankVac s.g (.rest v)) (flankHam s.g (.rest v))
      (flankVac s.h (.rest v)) (flankHam s.h (.rest v)) :=
  buy (r := counter) (h.eligible_g.side v) (h.eligible_h.side v)
    (side_price on_domain x rfl rfl) fun _ y =>
      h.sealed.g_equal (domain_zone y.1) (excludes y.2 (by norm_num)) v

theorem flank_vac (x : X ∈ Join.side) (v) :
    Price (0.999 * rate X) (flankVac s.g (.rest v) X) := by
  have le : 0.999 * rate X ≤ rate X := by unfold rate; split <;> fare
  by_cases y : X ∈ shoulder
  · have z : X ∈ landing := ⟨y, x.1.2⟩
    have b := buy (r := counter) (h.eligible_g.side v) (.paid .last)
      (side_price on_landing ⟨z, x.2⟩ rfl rfl)
      (fun _ w => (h.sealed.g_matches w.1 (excludes w.2 (by norm_num)) v).trans
        (by rw [finale, turn_rest]))
    exact b.transfer le ((earned_vac v z).mono le)
  · have w : Wax.wedge layout today X := ⟨x.1.1, by depths [shallow y]⟩
    apply (h.flank_paid x v).transfer le
    unfold rate
    split
    · exact (h.sealed.inner _ X w x.2).mono (by unfold reward; rw [← mul_assoc]; norm_num)
    case isFalse a => exact (h.sealed.outer _ X w a).mono (by rw [← mul_assoc]; norm_num)

theorem readyG [TrayBed] [Warden.Mix] [PassPlate] [TrayCoat] [Passport.Still]
    [Bowl.Serve] [Warden.Entry] : ReadyG s.anchor s.g where
  fit := h.dry.g_fit
  ready := h.eligible_g
  near := fun v _ x => h.sealed.g_near x v
  fake v X far := by
    have gap : ¬ Fuzzy |level X| (10 * dial.Hdiam) :=
      fun x => radius_fake.not_ge (far.trans (shoal_radius x).2)
    have fixed : s.start v X = Scenario.venue X := by
      refine (h.sealed.mix v X ?_).trans (Warden.Mix.paid.fake v X far)
      rcases le_total 0 (level X) with l|l
      · left; rw [abs_of_nonneg l] at gap; depths [gap]
      · right
        rw [abs_of_nonpos l] at gap
        apply Fuzzy.of_le
        rw [neg_mul, ← neg_neg (layout.level X)]
        exact neg_le_neg (by depths [gap])
    rw [g, Session.h, finale, turn_rest, turn_rest,
      show Call.tint (s.start v) X = (Scenario.venue X).map KC.ofK from
        congrArg (Matrix.map · KC.ofK) fixed,
      show Call.tint (LastBed.g v) X = (Scenario.venue X).map KC.ofK from
        congrArg (Matrix.map · KC.ofK) (Bowl.Serve.gross.fake v X far), dye_same]
  far v _ x := by rw [g_road x, finale, turn_rest]
  lens := h.side
  vac := fun v _ x => h.flank_vac x v

variable [ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory]

theorem hem {sc} (t : s.choir.Good sc) : Hem s.g (s.choir.wicket sc).P where
  stored := t.tune.stored
  prior := t.tune.prior
  fixed := t.tune.fixed
  aim {z} x hz := by
    have b := h.flank_paid x 0
    rw [Sky.rest_zero] at b
    have p := h.side.compare h.flank.lens hz.band b.close
    exact (t.tune.side hz x).sub_trans (by rw [← neg_sub]; exact p.neg)

/-! ### The patch -/

variable [Warden.Entry] [Warden.RepairTheory] [TrayBed] [Warden.Next] [Passport.Still]
  [Warden.Mix] [PassPlate] [TrayCoat] [Bowl.Serve] [Relay.Head] [Passport.Cover]
  [FrontTheory] [Forecast.Ready]

theorem prepared : s.choir.Ready where
  weather := h.weather
  dry := h.dry
  tune := setup_ready _ _ _ h.shutters h.fees
  reel_zero := rfl
  live_zero := rfl
  reel := h.record_h.mark
  live := h.record_finale.mark
  current := h.record_g.mark
  axis := h.axis
  shift := h.record_g.shift
  actual := h.record_g.actual
  main := fun x => h.faces_low x.1
  hold := h.faces_high

theorem solve [Theory] [CarryTheory] [Ark.RootTheorem] [ArcTheory] [ElemTheory]
    [T.Fill.Entry] [Prism] :
    ∃ w : Wicket, w.Clear ∧ w.bat.Charged aheadDay Radios.main.venue s.down ∧
      w.bat.Light aheadDay (s.eff s.g) (s.blade s.g) ∧
      w.bat.g = s.g ∧ ReadyG s.anchor s.g ∧ Hem s.g w.P := by
  have p := h.prepared
  obtain ⟨sc, t⟩ := p.tune.solve
  have q := p.good t
  exact ⟨_, q.wicket, q.charged, q.light, rfl, h.readyG, h.hem q⟩

end Ready
end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join
