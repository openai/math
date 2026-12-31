module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula.RiseFooting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.FolioRoute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbPress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Cape.Exchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoicePremium
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Plain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Energy

/-!
# Renewal gains and proposal for the mix

Complete both renewals (ADS dann). We get in the core

* the improved vacuum density estimates,
* the optical energy equation with the edited target.

Both have the high price away from the **next** aperture, or
above a depth under that aperture; and even the lesser price
makes it through rank two of the next year.

Importantly these estimates hold for the *actual equations of the mix*.
After making our proposal, we will be able to plug in such a mix,
provided

* the metric matches the proposal throughout the wake;
* the phase is unchanged from entry;
* no other heat contribution plays in the core.

Here we do the renewal given wake certificates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped D.Doors

/-!
# Wages and width envelope at low-depth renewal

We renew the shallower interval — ADS annular aperture renewal,
both effective equations — over two packet years. The current
throughput gaps towards this end lie inside a buffered angular wake,
away from the current aperture. We can work with both geometries
but *blank* the ink; restoring ink won't affect these equations
in the wake to the required prices.

Here:

* `orbit` for testing the wake weather.
* `cloud` and varying-width test geometry.
* `trial` families, on the two-year geometry with blank coats.
* Basic guarantees for all renewal proposals.
-/

section
namespace D.Tail.Rise

open Ultra ZoomCalc Stage Silo Stage.Scenario Nebula Campaign.Smear
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

def cloud : Cloud where
  b := hall.ann
  Z := wake
  t := window.mt
  rx := window.mx
  ry := window.my
  mv := window.mv
section
variable {p q : K4} {d : ℝ}

theorem sits (r : Ready) (h : cloud.sees p d) : Test p d :=
  ⟨r, h.1, h.2.1.1, h.2.2⟩

theorem row (r : Ready) (h : cloud.sees p d)
    (hq : q ∈ (cloud.stool p d).rows) : cloud.sees q d := by
  have t := sits r h
  have a := t.gap hq.1
  have b : High window.fee (q 3 - p 3) :=
    High.mono hq.2 (show _ ≤ window.my d from by price_tail [rates t.range])
  have t' := (t.radial a).1
  exact ⟨t'.band, (t.perturb a b).wake h.2.1, t'.exact⟩

end

theorem valid (r : Ready) : cloud.Valid footing where
  reg := r.ann
  depth x hx :=
    have h := bounds hx.1
    ⟨h.1, le_trans (show hall.level x ≤ _ by doors [lengths, h]) r.quiet_gap⟩
  turned x hx a := by
    rw [Sky.turn, Rotate.Iso.pos_az_eq]
    exact (r.shift ..).wake hx
  fee p d h := by
    have hd := rates (sits r h).range
    dsimp only [cloud,window]
    have j : 10000000 * footing < d := by price_tail [hd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      <;> linarith only [j, footing_pos]
  mono := by
    refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩ <;>
      exact mul_le_mul_of_nonneg_left h (by norm_num)
  cap := ⟨1.14 * window.dl, fun _ _ h =>
    mul_le_mul_of_nonneg_left (sits r h).range.2 (by norm_num)⟩
  rows _ _ h _ hq := (row r h hq).2.1
variable [Cast] [Hand] [NomNow] [NomNext] [TrayBed]

structure Fabric : Prop extends Buffer where
  gross : Warden.Gross ((y).x * c 93) hall (y).time venue (5 - (y).X⁻¹) TrayBed.g
  healthy (v x) : Healthy (TrayBed.g v x)
  now (v x) : Price (y).year.tol (TrayBed.g v x - NomNow.g v x)
  ahead (v x) : Price (z).year.tol (TrayBed.g v x - NomNext.g v x)
  near_next : Warden.Near hall (y).X NomNext.g
  lambda : Price 0 hall.lam
  far : ∃ b, ∀ x, 6 ≤ Hall.radius x → venue x = b
  high (x) : x ∈ window.zone → Hall.radius x < 5 - (y).X⁻¹

namespace Fabric

variable (b : Fabric) {h : Bed} (k : Fix h)
include b k

theorem packed : Warden.Gross basin.width hall (y).time venue (5 - (y).X⁻¹) (base h) where
  width := b.base_width k
  symm := b.symmetric k
  fake v x a := by
    have e : h v x = 0 := not_not.mp fun he => (b.high _ (fix_inside k he)).not_ge a
    change TrayBed.g _ _ + _ = _
    rw [b.gross.fake v x a, e, add_zero]
  time hs v x := b.time k _ _ _ _ hs
  axial hz v x := by
    change TrayBed.g _ _ + _ = _
    rw [b.gross.axial hz, k.deck.axial v x trivial, ← add_mul, ←mul_add]
    rfl

theorem clad [ArcTheory] : cloud.Clad (base h) where
  axial v x hx := (b.basin_deck k).axial v x hx.1
  wx v p hp hx := (b.basin_sound k).wx v p hp hx.1

theorem health [Warden.LowTheory] (v x) : Healthy (base h v x) := by
  refine (b.healthy v x).transfer (b.symmetric k v x) ?_
  change High _ (TrayBed.g _ _ + _ - _)
  rw [add_sub_cancel_left]
  exact (k.price v x).high (by price_tail [])

theorem wages (v x) :
    Price (y).year.tol (base h v x - NomNow.g v x) ∧
    Price (z).year.tol (base h v x - NomNext.g v x) := by
  have e : base h v x = TrayBed.g v x + h v x := rfl
  rw [e, add_sub_right_comm, add_sub_right_comm]
  exact ⟨(b.now _ _).add ((k.price v x).mono (by price_tail [])),
    (b.ahead _ _).add ((k.price v x).mono (by price_tail []))⟩

theorem visible [ElemTheory] :
    UniformZ basin.width (Function.uncurry (Passport.base (base h))) := by
  obtain ⟨M,a⟩ := b.far
  refine Breeze.base_width (g := Function.uncurry (base h)) (b.base_width k) (b := M) ?_ (by price_tail [])
  intro v x hx
  refine ((b.packed k).fake v x ?_).trans (a x hx)
  refine le_trans (sub_le_self _ (inv_nonneg.mpr ?_)) ((by norm_num : (5:K) ≤ 6).trans hx)
  exact (mon_pos _).le

theorem warm_turn (a : Sky) :
    G.Warm hall y (Orbit.pose (base h) a) := by
  intro x hx
  have small : |hall.level x| ≤ 10000 * (y).dial.a := by
    have ha := hx.2 1 zero_lt_one
    rw [map_one, ← dial_step] at ha
    exact ha.trans (by rw [show (4:K)+1 = 5 by norm_num]; doors [lengths])
  have tube := Door.tube b.ready.ann (small.trans
    (le_trans (by doors [lengths]) b.ready.quiet_gap))
  have small' : |hall.level (a.turn.pos x)| ≤ 10000 * ((y).X ^ 10)⁻¹ := by
    rw [lip_eq, Sky.turn, Rotate.Iso.pos_az_eq, b.ready.time, b.ready.rot]
    exact small
  have t := ((b.wages k (a 2) (a.turn.pos x)).2).mono
    (show (y).f ≤ _ by price_tail [])
  rw [b.near_next _ _ small', J.Eye.turn_gCart b.ready.ann.toRegular tube] at t
  have m : Price 0 a.turn.m := by
    intro i j
    rw [Sky.turn, Rotate.Iso.m_az, Rotate.Iso.azMat, Matrix.of_apply]
    split
    exacts [Price.one, Price.one, Price.cos _, Price.cos _, Price.sin _, (Price.sin _).neg, Price.zero]
  have mt : Price 0 a.turn.mᵀ := fun i j => m j i
  have j := (mt.mul t).mul m
  rw [zero_add, add_zero, mul_sub, sub_mul, ← mul_assoc a.turn.mᵀ _ a.turn.mᵀ,
    mul_assoc _ a.turn.mᵀ, ← mul_assoc a.turn.mᵀ a.turn.m, a.turn.orth, one_mul, mul_one] at j
  intro i k
  change Price _ (KC.ofK _ - KC.ofK _)
  rw [← KC.ofK_sub]
  exact (j i k).ofK

theorem warm (v) : G.Warm hall y (Call.tint (base h v)) := by
  have hw := warm_turn b k (Passport.calm v)
  unfold Orbit.pose at hw
  rw [Passport.base_calm] at hw
  exact hw

end Fabric
variable [T.Glide.Early] [RSky.Lamp]
variable [Relay.Press] [T.Disk.Engine]

def orbit : Orbit where
  «y» := current
  «z» := ahead
  short := fun _ => false
  slow := cells hall.lane .full
  fast := cells hall.lane .lite
  t := Toll.base (y).year
  Λ := hall.lam
  R := (y).x * c 99.4
  S := (y).x * c 99.7
  zone := wake

def trial (h : Bed) : Bundle where
  toCall := orbit.call
  l := current.ledger
  l' := ahead.ledger
  Λ := hall.lam
  coat := 0
  g := base h

theorem form (h) : (trial h).Form id current ahead :=
  ⟨.inl rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

namespace Fabric

variable (b : Fabric) {h : Bed} (k : Fix h)
include b k

theorem wears [ElemTheory] [Warden.LowTheory] [E.Size]
    (entry : Orbit.Entry cloud.tape (base h)) : orbit.Wears cloud.tape (base h) where
  toEntry := entry
  healthy := b.health k
  wide := ⟨(b.visible k).lifts, fun x => ((b.visible k).hol x).mono
    (disc_anti (by change _ ≤ (y).x * c 99.4; price_tail []))⟩
  penFee s _ v x := by
    cases s with
    | now => exact (b.wages k v x).1
    | ahead => exact (b.wages k v x).2
  guestFee := b.warm_turn k

open Rotate
theorem move (v : K) {s t} (hs : sweep.shifts s t) :
    (trial h).Move id (y).time v (v+s) t 0 where
  round := by rw [id_eq, id_eq, add_sub_cancel_left]; exact hs
  az := by rw [mul_zero, zero_div]; exact IntK.zero
  bed x _ := by
    rw [Iso.pos_az_shift, Iso.m_az, Iso.azMat_zero, Matrix.transpose_one, one_mul, mul_one]
    exact (b.packed k).time hs v x
  coat _ _ := Silo.Coat.Moves.zero _ _

variable [Geo.Widget]

theorem trial_ready [Warden.LowTheory] : (trial h).Ready false where
  slow := fun _ e => e
  fast := fun _ e => e
  empty := by simp
  lambda := b.lambda
  healthy := b.health k
  width := ⟨(b.base_width k).lifts, fun x => ((b.base_width k).hol x).mono (disc_anti
    (by change _ ≤ (y).year.B0; price_tail []))⟩
  coat _ _ := Silo.Coat.Ready.zero _ _ _
  now _ v x := (b.wages k v x).1
  ahead _ v x := (b.wages k v x).2
  warm _ := b.warm k

variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [Foyer.Seal]

theorem quote [Warden.LowTheory] [TwoTable] :
    (trial h).Quote id (y).time (z).year :=
  TwoTable.duo (form h) rfl (b.trial_ready k)

end Fabric

/-! ## Readings through the wake -/

variable [Geo.Widget]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker]

abbrev force (h : Bed) : Bed :=
  fun v x => ((trial h).E v x).map KC.re

variable [Foyer.Seal]

/-- What each trial reading is to include. -/
structure Reading (h : Bed) : Prop where
  fix : Fix h
  quote : (trial h).Quote id (y).time (z).year
  calm : orbit.Calm cloud.tape Set.univ (trial h).E (trial h).H

theorem Fabric.read [Warden.LowTheory] [TwoTable]
    [Relay.Head] [G.Office] [Orbital] {h} (b : Fabric)
    (world : orbit.Weather cloud.tape)
    (k : Fix h) (wear : orbit.Wears cloud.tape (base h)) :
    Reading h :=
  ⟨k,b.quote k,Orbital.blank world wear⟩

namespace Reading

open Rotate

variable {h : Bed} (r : Reading h)
include r

theorem real (v) : Call.tint (force h v) = (trial h).E v := by
  funext x
  refine Matrix.ext fun i j => ?_
  change (KC.ofK _) = _
  exact Shimmer.real_of_conj (r.quote.real_E ..)

theorem width [RawTheory] :
    UniformZ ((y).x * c 99.7) (Function.uncurry (force h)) := by
  refine RawTheory.uniform_matrix.mpr fun i j => ?_
  have e := RawTheory.uniform_matrix.mp r.calm.wide i j
  exact ⟨e.lifts.re, fun x _ hu hd => (e.hol x hu hd).re⟩

theorem clad [Press] (rdy : Ready) : cloud.Clad (force h) :=
  Press.real (valid rdy) (fun i j => (r.calm.density i j).2)

theorem sync (b : Fabric) {s t} (hs : sweep.shifts s t) (v) :
    (trial h).Sync v (v+s) (.az t 0) :=
  r.quote.sync (b.move r.fix v hs)

theorem deck [Press] (b : Fabric) :
    Campaign.Smear.Deck sweep.shifts bronze (force h) where
  axial v x hx := (r.clad b.ready).axial v x (reaches hx)
  period v x _ s t hs := by
    have m : (Iso.az t 0).mc = 1 := by
      rw [Iso.mc, Iso.m_az, Iso.azMat_zero]
      exact Iso.mc_ident
    dsimp only [force]
    rw [← Iso.pos_az_shift, (r.sync b hs v).density, Iso.mat, m, Matrix.transpose_one,
      one_mul, mul_one]

end Reading

end D.Tail.Rise
end

/-!
# Effective equations of the trial metrics at renewal

As in ADS, we will pose a renewal problem with *two* layers of
packet geometry. We need not fly either with ink. Indeed in
the slightly enlarged wake, any pen which could be carrying a
nonblank program is dark. And any effective field read there
requires data on just this same wake. This lets us:

* recoup, on the wake, existing accuracy (comparing with the
  one-year geometry);
* start renewal at considerably less cost, due to the price gap;
* use recovery with blank programs (no motion of drives need be
  assessed, in particular);
* eventually cash out, in a new configuration, accuracy gained in
  the renewal.

Here we apply ledger estimates to pass between these systems, and
prove the ingredients for the renewal oracle.
-/

section
namespace D.Tail.Rise
open ZoomCalc Stage Silo Stage.Scenario Nebula Invoice Scope

variable [Request] [Design] [Forecast]

/-! ## Two techniques for unpainted packets -/

section

variable [Zoom] [Pen.Press] [Stave.Theory]
variable {p r : Panel} {U : Set K4}

theorem clean (k : p.Good) (ink : p.ink = 0)
    (hu : Room (p.w 0) U)
    (w : ∀ e, Whole (p.snap.stave.wing e) U)
    (q) : p.Clean U q := by
  refine ⟨hu, fun x hx => ⟨k.ready.clean_of_whole hu w hx, ?_⟩⟩
  rw [ink]
  intro e t a _ _ i _ s
  change _ ∧ Price _ (_ * difZ (fun _ => (0:KC)) _ _)

  rw [difZ_const, mul_zero]
  exact ⟨⟨0,.const 0⟩, Price.zero⟩

theorem erase [Pen.Chief] [Guarantee] {W : Score.World}
    (k : p.Good) (k' : r.Good) (eqn : p.Same r)
    (hu : Room (p.w 0) U)
    (f : ∀ e, Fenced (p.snap.stave.wing e) U)
    (v : p.Visible W)
    (ink : p.ink = r.ink ∨ ∀ e, Dark (p.snap.stave.wing e) U) :
    p.Pair r W U := by
  refine ⟨⟨hu, k.ready.stable_of_fenced hu f⟩, v, eqn.pilots,
    Panel.HushedDiff.seedDiff ?_ k k' eqn⟩
  intro e t a hx hface i u p' _
  rcases ink with he | d
  · rw [he, sub_self]
    exact Price.zero
  · exact (k.ready.not_face_of_dark hu (d e) hx hface).elim

end

/-! ## Wake rates -/

variable [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

abbrev wage := Bundle.rateWorld hall.lam (z).year

abbrev localW := wage.loc wake

/-- Starting comparison price. -/
abbrev first : ℝ := 5 * (y).year.P 31

theorem broad {U} (hu : Room (width y) U) : wage.Wide U :=
  hu.mono (show _ ≤ (z).year.x * c 191 by price_tail [])

omit [Aperture] [Vista] in
theorem broader : width y ≤ width z := by price_tail []

omit [Aperture] [Vista] in
theorem first_le (i : Year.Rank) : first ≤ 0.99 * (z).year.cheap i := by
  have h : first ≤ 0.99 * (z).year.cheap 0 := by price_tail []
  refine h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num)) (by norm_num))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)) (by price_tail [])

structure Tier (U : Set K4) (q : ℝ) : Prop where
  zone : U ⊆ bronze
  wide : Room (width y) U
  tier : q = 20 * (z).year.P 2 ∨ (U ⊆ gold ∧ q = 20 * (z).year.P 31)

namespace Tier
variable {U : Set K4} {q : ℝ} (t : Tier U q)
include t

theorem region : U ⊆ wake := t.zone.trans reaches

theorem margin : q + 10^6*wage.w ≤ wage.e := by
  change _ + _ * ((z).year.x * c 191) ≤ (z).year.cap
  rcases t.tier with rfl | ⟨_,rfl⟩ <;> price_tail []

theorem affordable :
    U ⊆ gold ∨ q + 10^6*wage.w ≤ 0.99 * (z).year.cheap 4 := by
  rcases t.tier with rfl | ⟨h,_⟩
  · right
    change _ + _ * ((z).year.x * c 191) ≤ _
    price_tail []
  · exact .inl h

end Tier

/-! ## Books for one and two years -/

variable [Cast] [Hand] [NomNow] [NomNext]
variable [T.Glide.Early] [RSky.Lamp] [Relay.Press] [T.Disk.Engine] [Geo.Widget]

abbrev now := cells hall.lane .full
abbrev later := cells hall.lane .lite
abbrev steady := current.filmIssue

abbrev slow := D.Cape.panel current

abbrev fast (v : K) (i : Year.Cell) : Panel :=
  ⟨(z).year, i, ⟨(z).leaflet, ahead.lobby .lite v⟩, 0⟩

abbrev slowList (v : K) (a : Coat K KC) :=
  Invoice.Ledger.cells now (fun i _ => .pen (slow v a i))

abbrev fastList (v : K) :=
  Invoice.Ledger.cells later (fun i _ => .pen (fast v i))

/-- These ranks may be observed right through the wake. -/
abbrev lit (i : Year.Cell) : Prop := Geo.isLip i ∨ i.rank = 4

abbrev Blank (a : Coat K KC) : Prop := ∀ i ∈ now, lit i → a i = 0

/-- Requirement on a slow wing. -/
structure Slow (i : Year.Cell) (w : Wing K) : Prop where
  fenced : Fenced w wake
  whole : Whole w wake
  dark : ¬ lit i → Dark w wake

/-- Requirement on a fast wing. -/
structure Fast (i : Year.Cell) (w : Wing K) : Prop where
  fenced : Fenced w wake
  whole : Whole w gold
  nonA : i.rank ≠ 4 → Whole w wake

variable [Pen.Press] [Pen.Chief] [E.Size] [G.Office]

abbrev guest : Entry := .guest _ (steady.receipt 0 0)

/-- The geometry on which these invoices are issued. -/
structure Court : Prop where
  ready : Ready
  early (i) (_ : i ∈ now) (v e) : Slow i ((current.stave .full i v).wing e)
  late (i) (_ : i ∈ later) (v e) : Fast i ((ahead.stave .lite i v).wing e)
  guest_pair (p) (le : p ≤ wage.e) : Entry.Pair (localW p) wake guest guest
  guest_clean {U q} : Tier U q → guest.Clean wage U q

abbrev short (v : K) (a : Coat K KC) : Invoice.Ledger := [guest] ++ slowList v a
abbrev long (v : K) (a : Coat K KC) : Invoice.Ledger :=
  (fastList v ++ [guest]) ++ slowList v a

namespace Court

variable [Stave.Theory] [Guarantee]
variable (b : Court) {v : K} {a : Coat K KC} {p : ℝ} {U : Set K4}
include b

/-- To compare trial packets with those actually in play. -/
theorem slow_align (mask : Blank a)
    (l : (slowList v 0).Valid wage) (r : (slowList v a).Valid wage) :
    Align (localW p) wake (slowList v 0) (slowList v a) := by
  refine Align.cells_pair fun i hi => .pen ?_
  have k : (slow v 0 i).Valid wage :=
    l (.pen _) (Invoice.Ledger.mem_cells.mpr ⟨i,hi,rfl⟩)
  have k' : (slow v a i).Valid wage :=
    r (.pen _) (Invoice.Ledger.mem_cells.mpr ⟨i,hi,rfl⟩)
  have w := b.ready.wake_room
  refine erase k.toGood k'.toGood ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    (w.mono (width_lt_pen y i 0).le) (fun e => (b.early i hi v e).fenced)
    (D.Cape.visible w rfl) ?_
  by_cases h : lit i
  · exact .inl (mask i hi h).symm
  · exact .inr fun e => (b.early i hi v e).dark h

/-- At starting renewal accuracy even all the next-year packets
are beyond the price horizon. -/
theorem short_align (mask : Blank a)
    (l : (long v 0).Valid wage) (r : (short v a).Valid wage) :
    Align (localW first) wake (long v 0) (short v a) := by
  rw [long, Invoice.Ledger.valid_append, Invoice.Ledger.valid_append] at l
  rw [short, Invoice.Ledger.valid_append] at r
  have cap : first ≤ (z).year.cap := by price_tail []
  have clear : Align (localW first) wake (fastList v) [] := by
    refine .delete (Invoice.Ledger.forall_cells.mpr ?_)
    intro i hi
    have k : (fast v i).Valid wage :=
      l.1.1 (.pen _) (Invoice.Ledger.mem_cells.mpr ⟨i,hi,rfl⟩)
    exact .expensive (k.expensive99.mono (first_le i.rank))
  exact (clear.append (.pair (b.guest_pair first cap))).append (b.slow_align mask l.2 r.2)

theorem long_align (mask : Blank a)
    (l : (long v 0).Valid wage) (r : (long v a).Valid wage) :
    Align (localW wage.e) wake (long v 0) (long v a) := by
  rw [long, Invoice.Ledger.valid_append, Invoice.Ledger.valid_append] at l r
  refine Align.append (Align.append ?_ (.pair (b.guest_pair _ le_rfl))) (b.slow_align mask l.2 r.2)
  refine Align.cells_pair fun i hi => .pen ?_
  have k : (fast v i).Valid wage :=
    l.1.1 (.pen _) (Invoice.Ledger.mem_cells.mpr ⟨i,hi,rfl⟩)
  have w := b.ready.wake_room.mono broader
  exact erase k.toGood k.toGood (.refl _) (w.mono (width_lt_pen z i 0).le)
    (fun e => (b.late i hi v e).fenced) (D.Cape.visible w rfl) (.inl rfl)

/-- Clean or expensive at the renewal target tier. The taper of a fast A
wing does not need to be tracked through the lower tier: too expensive. -/
theorem purity (l : (long v 0).Valid wage) (t : Tier U p) :
    (long v 0).Pure wage U p := by
  rw [long, Invoice.Ledger.valid_append, Invoice.Ledger.valid_append] at l
  rw [long, Invoice.Ledger.pure_append, Invoice.Ledger.pure_append]
  refine ⟨⟨Invoice.Ledger.forall_cells.mpr ?_,?_⟩,Invoice.Ledger.forall_cells.mpr ?_⟩
  · intro i hi
    have k : (fast v i).Valid wage :=
      l.1.1 (.pen _) (Invoice.Ledger.mem_cells.mpr ⟨i,hi,rfl⟩)
    have c := clean k.toGood rfl
      (t.wide.mono (broader.trans (width_lt_pen z i 0).le))
    rcases t.affordable with a | a
    · exact .inl (c (fun e => (b.late i hi v e).whole.sub a) p)
    by_cases h : i.rank = 4
    · rw [← h] at a
      exact Entry.Expensive.pure k.expensive99 a t.margin
    · exact .inl (c (fun e => ((b.late i hi v e).nonA h).sub t.region) p)
  · intro e he
    rw [List.mem_singleton.mp he]
    exact (b.guest_clean t).pure
  · intro i hi
    have k : (slow v 0 i).Valid wage :=
      l.2 (.pen _) (Invoice.Ledger.mem_cells.mpr ⟨i,hi,rfl⟩)
    exact .inl (clean k.toGood rfl (t.wide.mono (width_lt_pen y i 0).le)
      (fun e => (b.early i hi v e).whole.sub t.region) p)

end Court

/-! ## Entry and exit ties -/

open Campaign.Smear
variable [G.Maker] [TrayBed] [Foyer.Seal]

abbrev Signed (a : Bundle) := a.Quote id (y).time (z).year

section
variable [TrayCoat]

abbrev morning :=
  D.Cape.annual current hall.lam true id TrayCoat.f TrayBed.g

abbrev evening (g : Bed) : Bundle where
  toCall := orbit.call
  l := current.ledger
  l' := ahead.ledger
  Λ := hall.lam
  coat := TrayCoat.f
  g := g

abbrev Carry := ∀ v, Blank (TrayCoat.f v)

variable [RawTheory] [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [Stave.Theory] [Guarantee] [Foyer.ReceiptTheory]

theorem Court.first_tie (b : Court) (a : Carry)
    (r : Reading 0) (q : Signed morning)
    (v : K) {x} (hx : x ∈ wake) :
    Prize.Tie first x ((trial 0).prize v) (morning.prize v) := by
  have cap : first ≤ (z).year.cap := by price_tail []
  refine D.Cape.exchange (r.quote.invoice v) (q.invoice v)
    (r.quote.film.frame v) (q.film.frame v) (broad b.ready.wake_room)
    cap (fun _ _ => add_zero _) ?_ hx
  have l := (r.quote.invoice v).valid
  have r := (q.invoice v).valid
  have e : morning.invoice v = short v (TrayCoat.f v) := by
    rw [Bundle.invoice, Call.invoice, show morning.fast = ∅ from rfl,
      Invoice.Ledger.year_empty]
    rfl
  rw [e] at r ⊢
  exact b.short_align (a v) l r

theorem Court.end_tie (b : Court) (a : Carry) {g h}
    (r : Reading h) (q : Signed (evening g))
    (v : K) (beds : ∀ x ∈ wake, base h v x = g v x)
    {x} (hx : x ∈ wake) :
    Prize.Tie wage.e x ((trial h).prize v) ((evening g).prize v) :=
  D.Cape.exchange (r.quote.invoice v) (q.invoice v)
    (r.quote.film.frame v) (q.film.frame v) (broad b.ready.wake_room)
    le_rfl beds (b.long_align (a v) (r.quote.invoice v).valid (q.invoice v).valid) hx

end

/-! ## Changing trial metric -/

variable [Guarantee] [RawTheory] [Foyer.ReceiptTheory]

namespace Reading
variable {h k : Bed} (r : Reading h) (s : Reading k)
include r s

theorem compare (v : K) {p}
    (gap : ∀ x, Price p (h v x - k v x)) :
    Difference wage Set.univ p
      ((trial h).bed v) ((trial h).E v) ((trial h).H v)
      ((trial k).bed v) ((trial k).E v) ((trial k).H v) := by
  refine (r.quote.invoice v).self (s.quote.invoice v) (r.quote.visible v) ?_
  intro x i j
  change Price _ (KC.ofK (base h v x i j) - KC.ofK (base k v x i j))
  rw [← KC.ofK_sub]
  refine Price.ofK ?_
  change Price _ ((TrayBed.g v x i j + h v x i j) - (TrayBed.g v x i j + k v x i j))
  rw [add_sub_add_left_eq_sub]
  exact gap x i j

variable [Warden.LowTheory] [Plate.ShellTheory] [Foyer.FrameTheory]

theorem graph (v x ξ) (hξ : ExactPrice 0 ξ) : Price (3*(y).year.P 31)
    (((trial h).prize v).graph (x,ξ) - ((trial k).prize v).graph (x,ξ)) := by
  have w := r.compare s v fun x => (r.fix.price v x).sub (s.fix.price v x)
  have f := r.quote.film.frame v
  have f' := s.quote.film.frame v

  have hb : (x, ξ) ∈ Plate.band := hξ
  refine f'.compare f hb ?_ ?_
  · change High 0 ((TrayBed.g v x + h v x) - (TrayBed.g v x + k v x))
    rw [add_sub_add_left_eq_sub]
    exact ((r.fix.price v x).sub (s.fix.price v x)).high (by price_tail [])
  · have d := (w.action _ (f'.band_read hb)).re
    rw [Pi.sub_apply, KC.sub_re] at d
    change Price _ ((trial h).Hre v _ - (trial k).Hre v _) at d
    rw [f'.zero hb, sub_zero] at d
    refine d.mono ?_
    change _ ≤ min (z).year.cap (_ - 10000*((z).year.x * c 191))
    exact le_min (by price_tail []) (by price_tail [])

end Reading

end D.Tail.Rise
end

/-!
# Near optical edit

This corresponds to also amending the accuracy of the normal-form Hamiltonian
during level renewal in ADS. In the wake we have a new effective
Hamiltonian on a basis compatible with both years. The mixed plate
phase here is **exactly zero**: thus we can paste this energy almost
directly. Even its exact axial symmetry where pasted is useful.

Interface to the effective-field calculation:

* `Radiance`: the effective graph (after renewal), with its comparison
  to the incoming target.
* `Screen`: depth and aperture mask, with strict margins.
* `light`: the edit. It is small on the whole band, via unit momenta.
* `plateau`: exact target after edit, in the plateau.

Movement, pocket-width and radial-solver conditions are on the metric
and the effective density; there is no such requirement here.
-/

section
namespace D.Tail.Rise

open Ultra ZoomCalc Stage Stage.Scenario Silo Nebula

section
variable [Zoom]
open Plate

theorem time_pt (s) (q : Pt K) : (shift s q).1 = AxK.shiftT s q.1 := by
  ext i
  cases i using Fin.cases <;> simp [shift, AxK.shiftT]
  rfl

private theorem paid_unit {f : Fn K} {e : ℝ} (hc : Conic f)
    (hp : ∀ x ξ, ξ ⬝ᵥ ξ = 1 → Price e (f (x, ξ))) : Paid e f := by
  intro q hq
  have ne := ne_zero_of_mem_band hq
  let r := K.sqrt (q.2 ⬝ᵥ q.2)
  have pos : 0 < q.2 ⬝ᵥ q.2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (.symm (mt dotProduct_self_eq_zero.mp ne))
  have rp : 0 < r := K.sqrt_pos.mpr pos
  have h : Price 0 r := by
    have ξ := (mem_band.mp hq).price
    have d : Price 0 (q.2 ⬝ᵥ q.2) := Price.sum (fun i _ => by simpa using (ξ i).mul (ξ i))
    simpa using d.sqrt
  have u : Price e (f (zoom r⁻¹ q)) := by
    apply hp
    have d : q.2 ⬝ᵥ q.2 = r^2 := (K.sq_sqrt pos.le).symm
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, d]
    field_simp
  rw [hc ne (inv_pos.mpr rp)] at u
  simpa only [zero_add, mul_inv_cancel_left₀ rp.ne'] using h.mul u

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-- Target core for both estimates. -/
def core : Set K4 :=
  {x | (0.4e-6 * (z).dial.W ≤ hall.level x ∧ hall.level x ≤ 2.3 * (y).dial.a) ∧
    ¬ (y).dial.Admit hall.ann 135 x}

theorem into : core ⊆ bronze := fun _ h =>
  ⟨zone.mpr (by doors [lengths, h.1]),
    fun a => h.2 (a.mono (y).scale.Δ_pos.le (by norm_num))⟩

abbrev aperture : ℝ := (y).x * c 99.95

structure Screen (μ : K4 → K) : Prop where
  hol : UniformZ aperture μ
  price (x) : Price 0 (μ x)
  time (s x) : μ (AxK.shiftT s x) = μ x
  rot (s x) : μ (AxK.rot s x) = μ x
  dark {x} : μ x ≠ 0 → x ∈ bronze ∧ hall.level x < 8.5 * (y).dial.a
  shine {x} : x ∈ core → μ x = 1

/-- Passage from old graph to effective energy. -/
structure Radiance (P : Plate.Suite K) (G : Plate.Family K) : Prop where
  joint : Plate.Joint aperture G
  round (s t) : sweep.shifts s t → Plate.Holds G s t
  axial (v q) : q ∈ Plate.slit → q.1 ∈ bronze → Plate.AxialAt (G v) q
  paid (v x) : x ∈ bronze → ∀ ξ, ξ ⬝ᵥ ξ = 1 →
    Price (3 * (y).year.P 31) (G v (x,ξ) - (P v).H (x,ξ))

omit [Aperture] [Vista] in
theorem aperture_pos : 0 < aperture := by price_tail []

def light (P : Plate.Suite K) (G : Plate.Family K) (μ : K4 → K) : Plate.Family K :=
  fun v q => μ q.1 * (G v q - (P v).H q)

namespace Radiance

variable {P : Plate.Suite K} {G : Plate.Family K} {μ : K4 → K}
variable (h : Radiance P G) (hs : Screen μ) (hp : Plate.Ready hall y P)

include h hs hp

open Plate

omit hs in
theorem conic (v) : Conic (light P G μ v) := by
  intro q hq r hr
  rw [light, light, h.joint.conic v hq hr, hp.works.graph.conic v hq hr, ← mul_sub, mul_left_comm]
  rfl

theorem paid_light (v) : Paid (3 * (y).year.P 31) (light P G μ v) := by
  refine paid_unit (conic h hp v) (fun x ξ hu => ?_)
  by_cases k : μ x = 0
  · simp [light, k]
  simpa only [zero_add] using! (hs.price x).mul (h.paid v x (hs.dark k).1 ξ hu)

omit hp in
theorem rot_light (v q) (hq : q ∈ slit) (s) (he : (P v).H (rot s q) = (P v).H q) :
    light P G μ v (rot s q) = light P G μ v q := by
  rw [light, light, he, show (rot s q).1 = AxK.rot s q.1 from rfl, hs.rot]
  by_cases k : μ q.1 = 0
  · simp [k]
  rw [h.axial _ _ hq (hs.dark k).1 s]

theorem joint_light : Joint aperture (light P G μ) := by
  have M : Joint0 aperture (fun _ q => μ q.1) :=
    ⟨aperture_pos.le, fun _ _ _ _ _ => rfl, fun x _ =>
      (hs.hol.hol x.2.1).comp Hol.id.snd.fst (fun _ a => a.snd.fst),
      LiftsOn.id.snd.fst.post hs.hol.lifts,
      fun _ q _ => (hs.price q.1).mono (neg_nonpos_of_nonneg aperture_pos.le)⟩
  exact (h.joint.sub (hp.works.graph.mono (by price_tail []))).mask M
    (fun v => (paid_light h hs hp v).mono (by price_tail []))

omit hp h in
theorem high (P G) (v q) (hq : 9 * (y).dial.a ≤ hall.level q.1) : light P G μ v q = 0 := by
  have m : μ q.1 = 0 := by
    by_contra k
    exact (hs.dark k).2.not_ge (by doors [lengths, hq])
  simp [light, m]

theorem edit : Edit hall y P (light P G μ) where
  joint := joint_light h hs hp
  periods := {
    round s t ht v q hq := by
      rw [light, light, time_pt, hs.time, h.round s t ht v hq]
      exact congrArg (fun a => μ q.1 * (G v q - a)) (hp.graph_periods.round s t ht v hq)
    spin v s ht q hq := rot_light h hs _ _ hq _ (hp.graph_periods.spin v _ ht _ hq)
  }
  axial v q hq _ ha s := rot_light h hs _ _ hq _ (ha s)
  zero v q _ a := high hs _ _ _ _ (by
    have b := a.2.1
    rw [floorLevel, hem, lip_eq] at b
    doors [lengths, b])

end Radiance

section

variable {P : Plate.Suite K} {G : Plate.Family K} {μ : K4 → K}
variable (r : Nebula.Ready) (hp : Plate.Ready hall y P)
include r hp

open Plate

theorem still [Theory] {w : ℝ} {Q} (hw : Works w Q) (he : ∀ v, (Q v).S = (P v).S)
    (v) {q} (hq : q ∈ slit) (hx : q.1 ∈ basin.zone) : (Q v).target q = (Q v).H q := by
  refine ((hw.valid v).read.still hq ?_).2
  obtain ⟨d, hd⟩ := exists_exact (show q.2 ≠ 0 from hq)
  rw [he]
  filter_upwards [disc_mem_nhdsZ d, disc_mem_nhdsZ (Scope.width y)] with p a b
  have ne : p.2 ∈ ({ξ | ξ ≠ 0} : Set (Fin 3 → K)) := by
    change p.2 ≠ 0
    rw [show p.2 = q.2 + (p.2 - q.2) from (add_sub_cancel ..).symm]
    exact (hd.add a.snd).low.ne_zero
  have hi := bounds ((r.width hx b.fst).larger hx)
  apply hp.near _ _ ne
  rw [hem, lip_eq, abs_of_pos hi.1]
  doors [hi, lengths]

theorem tray_target [Theory] (v) {q} (hq : q ∈ slit) (hx : q.1 ∈ basin.zone) :
    (P v).target q = (P v).H q :=
  still r hp hp.works (fun _ => rfl) v hq hx

/-- On the plateau, this edit sets the target exactly to the effective
energy. Allows for a second edit invisible on this particular slit point. -/
theorem plateau [Theory] (hs : Screen μ)
    {w : ℝ} {Q} (hw : Works w Q) (he : ∀ v, (Q v).S = (P v).S)
    (v) {q} (hq : q ∈ slit) (hx : q.1 ∈ core)
    (hh : (Q v).H q = (P v).H q + light P G μ v q) :
    (Q v).target q = G v q := by
  rw [still r hp hw he v hq (bigger (into hx).1), hh, light, hs.shine hx, one_mul, add_sub_cancel]

end

/-! ## A screen -/

theorem screen [VisorTheory] [Warden.RepairTheory] (r : Ready) :
    ∃ μ, Screen μ := by
  have hp : 0 < (y).dialPrices.Δ := by price_tail []
  obtain ⟨φ, f⟩ := VisorTheory.visor r.ann hp (y).scale.Δ_pos (y).scale.Δ.low
    (j := 140) (by norm_num)
  obtain ⟨β, b⟩ := VisorTheory.drape r.ann hp.le f.uniform f.range f.turn f.rev
  have on (x) (hx : x ∈ window.zone) :
      ((y).dial.Admit hall.ann 185 x → β x = 1) ∧
      (¬ (y).dial.Admit hall.ann 135 x → β x = 0) := by
    have depth := bounds (bigger hx)
    have near : hall.ann.Near (hall.ann.pitch x) :=
      r.ann.quiet_near (Door.quiet r.ann <| show |hall.level x| ≤ _ by
        rw [abs_of_pos depth.1]; doors [depth, r.quiet_gap])
    obtain ⟨q, hq, rfl⟩ := r.ann.onto (r.tube (bigger hx))
    rw [r.ann.pitch_chart hq] at near
    rw [b.near q near, Dial.admit_chart r.ann hq, Dial.admit_chart r.ann hq]
    exact ⟨fun a => f.on (a.mono (y).scale.Δ_pos.le (by norm_num)),
      fun a => not_not.mp fun h => a ((f.support h).mono (y).scale.Δ_pos.le (by norm_num))⟩
  let l := 0.3e-6 * (z).dial.W
  let u := 2.4 * (y).dial.a
  let d := 0.1e-6 * (z).dial.W
  have dpos : 0 < d := mul_pos (by norm_num) lengths.1
  have wide : 1e40 * (y).dial.a ≤ hall.ann.a * hall.ann.wide / 2 := by
    refine r.quiet_gap.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ r.ann.a.pos.le) (by norm_num))
    linarith only [r.ann.quiet_small, r.ann.near_small, r.ann.quiet.pos]
  let g (t : K) (x : K4) := K.smoothTransition ((hall.level x - t)/d)
  have zero (t x) (h : hall.level x ≤ t) : g t x = 0 :=
    K.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) dpos.le)
  have one (t x) (h : t + d ≤ hall.level x) : g t x = 1 :=
    K.smoothTransition.one_of_one_le ((le_div_iff₀ dpos).mpr (by rw [one_mul]; exact le_sub_left_of_add_le h))
  have ud : u + d ≤ 2.5 * (y).dial.a := by
    dsimp only [u,d]
    linarith only [lengths]
  have hol (t) (h : 0 ≤ t ∧ t ≤ u) :
      UniformZ (2*footing + (z).dialPrices.W) (g t) := by
    refine Warden.RepairTheory.ramp r.ann ?_ ?_ (by price_tail []) ?_
    · rw [abs_of_nonneg h.1]
      exact h.2.trans (by dsimp only [u]; doors [lengths, wide])
    · rw [abs_of_nonneg (add_nonneg h.1 dpos.le)]
      exact (add_le_add_left h.2 d).trans (ud.trans (by doors [lengths, wide]))
    · dsimp only [d]
      ezprice [(z).scale.W]
  have lu : 0 ≤ l ∧ l ≤ u := by dsimp only [l,u]; doors [lengths]
  have L := hol l lu
  have U := hol u ⟨lu.1.trans lu.2, le_rfl⟩
  refine ⟨fun x => (g l x - g u x) * (1 - β x), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(L.lifts.sub U.lifts).mul ((LiftsOn.const 1).sub b.uniform.lifts), fun x =>
      (((L.hol x).sub (U.hol x)).mono (disc_anti (by price_tail []))).mul
        ((Hol.const 1).sub ((b.uniform.hol x).mono (disc_anti (by price_tail []))))⟩
  · intro x
    have p (t) : Price 0 (g t x) := Price.smoothTransition _
    simpa only [zero_add] using ((p l).sub (p u)).mul
      (Price.one.sub (Price.one.of_le (b.range x).1 (b.range x).2))
  · intros; simp only [g, r.time, b.time]
  · intros; simp only [g, r.rot, b.rot]
  · intro x h
    have gl : l < hall.level x := by
      by_contra! k; simp [zero l x k, zero u x (k.trans lu.2)] at h
    have gu : hall.level x < 2.5 * (y).dial.a := by
      by_contra! k; simp [one u x (ud.trans k), one l x ((add_le_add_left lu.2 d).trans (ud.trans k))] at h
    dsimp only [l] at gl
    have hx := (zone (x := x)).mpr (by doors [gl, gu, lengths])
    exact ⟨⟨hx, fun a => h (by simp [(on x hx).1 a])⟩, by doors [gu, lengths]⟩
  · intro x hx
    have k : l + d ≤ hall.level x := by
      dsimp only [l,d]
      linarith only [hx.1.1]
    have j : hall.level x ≤ u := by dsimp only [u]; doors [hx.1, lengths]
    rw [one l x k, zero u x j, (on x (into hx).1).2 hx.2]
    ring

end D.Tail.Rise
end

/-!
# Symmetries of graph reading

* Infinitesimal homogeneity at a zero from momentum dilation.
* `read_rigid`: spacetime symmetry (forward) on the nominal
  metric and Hamiltonian gives symmetry of the energy graph. No
  regularity or homogeneity assumption.
-/

section
namespace Prize

open ZoomCalc Plate Filter Rotate
open scoped Matrix

variable [Zoom]

private theorem central_real {H : FullFn K}
    (h : ∀ x p, ExactPrice 0 p → ∀ᶠ a in nhdsZ (1 : K), H (x, a • p) = a^2 * H (x,p)) :
    Central H := by
  rintro ⟨x, p⟩ hp hz
  refine HasDifZ.difZ (hasDifZ_line_iff.mp ((HasDifZ.const 0).congr ?_))
  have e : Tendsto (fun t : K => 1 + t) (nhdsZ 0) (nhdsZ 1) := by
    simpa using ((LimZ.const (1 : K)).add (LimZ.id (x := (0 : K)))).tendsto
  filter_upwards [e.eventually (h x p hp)] with t ht
  simpa [hz, add_smul, OpticK.euler] using ht.symm

private theorem central_re {H : Full K → KC}
    (h : ∀ x p, ExactPrice 0 p → ∀ᶠ a : K in nhdsZ (1 : K),
      H (x, a • p) = (a : KC)^2 * H (x,p)) :
    Central (fun z => (H z).re) := by
  refine central_real (fun x p hp => ?_)
  filter_upwards [h x p hp] with a ha
  rw [ha]
  simp [sq]

section
open J J.Eye

private theorem band_iff {q : Pt K} : q ∈ band ↔ ExactPrice 0 (len q) := by
  refine ⟨mag_exact, fun h => ?_⟩
  change ExactPrice 0 (mag q.2) at h
  have ne : q.2 ≠ 0 := fun e => h.ne_zero (by simp [mag, e])
  exact mem_band.mpr (by simpa only [mag_dir_smul ne, zero_add] using h.smul (dir_exact ne))

private theorem norm_band {q : Pt K} (hne : len q ≠ 0) : zoom (len q)⁻¹ q ∈ band :=
  mem_band.mpr (dir_exact (fun e => hne (by simp [len, e])))

variable (t θ : K)
private abbrev az : D.Sky := ![t, θ, 0]

private theorem rigid_len (q : Pt K) : len (rigid t θ q) = len q :=
  mag_swing (az t θ) _

private theorem rigid_zoom (q : Pt K) (c : K) : rigid t θ (zoom c q) = zoom c (rigid t θ q) :=
  Prod.ext rfl (swing_smul (az t θ) _ _)

private theorem rigid_band (q : Pt K) : rigid t θ q ∈ band ↔ q ∈ band := by
  rw [band_iff, band_iff, rigid_len]

local notation "A" => Iso.az t θ

private theorem rigid_fst (q : Pt K) : (rigid t θ q).1 = (A).pos q.1 :=
  congrArg Prod.fst (yaw_eq (az t θ) q)

private theorem rigid_ktx (q : Pt K) (τ) : ktx τ (rigid t θ q).2 = (A).m *ᵥ ktx τ q.2 :=
  ktx_swing (az t θ) _ _

private theorem rigid_snd (q : Pt K) : (rigid t θ q).2 = ksp ((A).m *ᵥ ktx 0 q.2) := by
  rw [← rigid_ktx, ksp_ktx]

private theorem rigid_rot (q : Pt K) : rigid 0 θ q = rot θ q :=
  shift_zero _

private theorem rigid_shift (q : Pt K) : rigid t 0 q = shift t q := by
  refine Prod.ext ?_ ?_
  · rw [rigid_fst, Iso.pos_az_shift]
    funext i
    cases i using Fin.cases <;> simp [AxK.shiftT, shift, ksp, ktx]
  · rw [rigid_snd, Iso.m_az, Iso.azMat_zero, Matrix.one_mulVec, ksp_ktx]
    rfl

variable {g g' : BedFn K}

private theorem rigid_root (q : Pt K) (hg : g' ((A).pos q.1) = (A).m * g q.1 * (A).mᵀ) :
    N g' (rigid t θ q) = N g q := by
  rw [N, rigid_fst]
  exact turn_root (a := az t θ) hg q.2
end

variable (t θ : K)
variable {g g' : BedFn K} {H H' : FullFn K}
local notation "A" => Iso.az t θ

/-- Pointwise forward symmetry implies symmetry on reading the graph. -/
private theorem read_rigid (q : Pt K)
    (hg : g' ((A).pos q.1) = (A).m * g q.1 * (A).mᵀ)
    (hH : ∀ p, ExactPrice 0 p → H' ((A).pos q.1, (A).m *ᵥ p) = H (q.1, p)) :
    read g' H' (rigid t θ q) = read g H q := by
  have on (z : Pt K) (hz : z ∈ band) (he : z.1 = q.1) :
      top (N g') H' (rigid t θ z) = top (N g) H z := by
    refine top_congr ((rigid_band ..).mpr hz) hz (rigid_root t θ z (he ▸ hg)) ?_
    intro τ hτ
    change H' (_, ktx _ _) = H (_, _)
    rw [rigid_ktx, rigid_fst, he]
    exact hH _ (hang_band hz hτ)
  by_cases h : q ∈ band
  · exact on q h rfl
  rw [read, read, top_off ((rigid_band ..).not.mpr h), top_off h, rigid_len, ← rigid_zoom]
  by_cases hz : len q = 0
  · rw [hz, zero_mul, zero_mul]
  have hr := norm_band hz
  rw [← top_on hr, ← top_on ((rigid_band ..).mpr hr), on _ hr rfl]

end Prize
end

/-!
# Proposal and tender
-/

section
namespace D.Tail.Rise
open ZoomCalc Stage Silo Stage.Scenario Nebula Invoice Campaign.Smear
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]
variable [TrayBed] [TrayPlate] [NomNow] [NomNext]
variable [T.Glide.Early] [RSky.Lamp] [Relay.Press] [T.Disk.Engine] [Geo.Widget]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [TrayCoat]
variable [Foyer.Seal]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Opportunities in the mix. -/
structure Closing (g : Bed) (heat : Plate.Family K) (w : ℝ) (mix : Bed) (Q : Plate.Suite K) : Prop where
  quote : Signed (evening mix)
  metric (v x) : x ∈ wake → g v x = mix v x
  works : Plate.Works w Q
  phase (v) : (Q v).S = (TrayPlate.p v).S
  energy (v q) : q ∈ Plate.slit → q.1 ∈ core →
    (Q v).H q = (TrayPlate.p v).H q + heat v q

def upper (x : K4) : Prop :=
  0.39 * (z).dial.Hdiam ≤ hall.level x ∨ ¬ (z).dial.Admit hall.ann 392 x

structure Proposal (g : Bed) (heat : Plate.Family K) : Prop where
  fabric : Fabric
  metric : ∃ h, Fix h ∧ g = base h
  edit : Plate.Edit hall y TrayPlate.p heat
  paid (v) : Plate.Paid (3 * (y).year.P 31) (heat v)
  upper_zero (v) : ∀ q ∈ Plate.slit, 9 * (y).dial.a ≤ hall.level q.1 → heat v q = 0
  fits {w mix Q} (close : Closing g heat w mix Q) (v x) (hx : x ∈ core) (μ : K) :
    let prize := (evening mix).prize v
    prize.Fits hall μ (14 * (z).year.P 2) (Q v) x ∧
    (upper x → prize.Fits hall μ (14 * (z).year.P 31) (Q v) x)

abbrev energy (h : Bed) : Plate.Family K :=
  fun v => ((trial h).prize v).graph

variable [G.Office]

/-- Certificates we will supply when the wake is nonvacuous. -/
structure Resource : Prop extends Court where
  read {h} : Fix h → Reading h
  carry : Carry
  morning_quote : Signed morning

  fresh (v x) : x ∈ bronze →
    Price first ((morning.prize v).E x) ∧
    ∀ ξ, ξ ⬝ᵥ ξ = 1 →
      Price first ((TrayPlate.p v).target (x,ξ) - (morning.prize v).graph (x,ξ))

end

/-- Voucher for use after the mix. -/
class Tendered [CapeHands] : Prop where
  proposal [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Proposal CapeHands.g CapeHands.heat

/-! ## Optical reading in the wake -/

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

namespace Reading

omit [TrayPlate] [TrayCoat]

variable (b : Fabric) {h} (r : Reading h)
include r b

theorem film : Prize.Film orbit.S (Bundle.wage (z).year) (base h) (trial h).Hre where
  width_pos := by unfold orbit; price_tail []
  pay := by unfold orbit; price_tail []
  healthy := r.quote.film.healthy
  body :=
    have w := b.base_width r.fix
    ⟨w.lifts, fun x => (w.hol x).mono (disc_anti (by unfold orbit; price_tail []))⟩
  hol p hp := fun _ u e => (r.calm.hol p.1 p.2.1 p.2.2 trivial hp u e).re
  lifts := r.quote.film.lifts
  price := r.quote.film.price

theorem joint [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory] :
    Plate.Joint aperture (energy h) := by
  have central (v) : Plate.Central ((trial h).Hre v) :=
    Prize.central_re fun x p hp => Filter.eventually_of_mem (disc_mem_nhdsZ 0) fun a ha =>
      r.quote.euler _ _ _ _ hp ha
  exact ((r.film b).joint central).mono (by unfold orbit; price_tail [])

open Rotate

theorem holds (s t) (hs : sweep.shifts s t) : Plate.Holds (energy h) s t := by
  intro v q _
  rw [← Prize.rigid_shift]
  refine Prize.read_rigid _ _ q ?_ ?_
  · rw [Iso.pos_az_shift, Iso.m_az, Iso.azMat_zero, Matrix.transpose_one,
      one_mul, mul_one]
    exact b.time r.fix v _ _ _ hs
  · intro p hp
    exact congrArg KC.re ((r.sync b hs v).ham _ p hp)

theorem axial (v q) (hx : q.1 ∈ bronze) : Plate.AxialAt (energy h v) q := by
  intro θ
  rw [← Prize.rigid_rot]
  refine Prize.read_rigid _ _ q ?_ ?_
  · rw [Iso.pos_az_rot, Iso.m_az, Iso.azMat_eq_rotM]
    exact (b.deck r.fix).axial _ _ hx.1 _
  · intro p hp
    rw [Iso.pos_az_rot, Iso.m_az, Iso.azMat_mulVec_eq_rot]
    exact congrArg KC.re (r.calm.axial v _ p (reaches hx) hp θ)

end Reading

variable [RawTheory] [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [G.Office] [Stave.Theory] [Guarantee] [Foyer.ReceiptTheory] [ArcTheory]

namespace Resource
variable (c : Resource)
include c

theorem tie (v x) (hx : x ∈ bronze) :
    Prize.Tie first x ((trial 0).prize v) (morning.prize v) :=
  c.first_tie c.carry (c.read fix_zero) c.morning_quote _ (reaches hx)

theorem start (v x) (hx : x ∈ bronze) :
    Price (4.8 * (y).year.P 31) (force 0 v x) := by
  have w := (c.tie v x hx).E.add (c.fresh v x hx).1
  rw [sub_add_cancel] at w
  exact fun i j => (w i j).re.mono (by price_tail [])

variable (b : Fabric) (hp : Plate.Ready hall y TrayPlate.p)
include b hp

theorem radiant [Plate.Theory] {h} (k : Fix h) : Radiance TrayPlate.p (energy h) where
  joint := (c.read k).joint b
  round := (c.read k).holds b
  axial v q _ := (c.read k).axial b v q
  paid v x hx ξ hu := by
    have hb := Purse.band hu x
    rw [← tray_target c.ready hp v (Plate.band_subset_slit hb) (bigger hx.1)]
    refine ((c.read k).graph (c.read fix_zero) v x ξ hb).sub_trans ?_
    exact (((c.tie v x hx).graph ξ hb).sub_trans
      ((c.fresh v x hx).2 ξ hu).sub_symm).mono (by price_tail [])

/-- When the wake is nonvacuous. -/
theorem settle [Plate.Theory] [Dynasty] [VisorTheory] [Warden.RepairTheory]
    (hm : lane = .main) (w : Oracle force) :
    ∃ g heat, Proposal g heat := by
  obtain ⟨h,k,earn⟩ := Dynasty.solve hm w
  obtain ⟨mask,hs⟩ := screen b.ready
  have rad := c.radiant b hp k
  refine ⟨base h, light TrayPlate.p (energy h) mask, b, ⟨h,k,rfl⟩,
    rad.edit hs hp, rad.paid_light hs hp,
    fun v q _ => Radiance.high hs _ _ _ _, ?_⟩
  intro ω mix Q close v x hx μ
  have ee := earn v x (by doors [hx.1, lengths]) (by doors [hx.1, lengths])
    (fun a => hx.2 (a.mono (y).scale.Δ_pos.le (by norm_num)))
  have tie := c.end_tie c.carry (c.read k) close.quote v (close.metric v) (reaches (into hx))
  have trial_fit (p) (hF : Price p (force h v x)) :
      ((trial h).prize v).Fits hall μ p (Q v) x := by
    constructor
    · intro i j
      change Price _ ((trial h).E _ _ _ _)
      rw [← (c.read k).real]
      exact (hF i j).ofK
    · intro ξ hu _
      have hq := Plate.band_subset_slit (Purse.band hu x)
      rw [plateau b.ready hp hs close.works close.phase v hq hx (close.energy _ _ hq hx)]
      change Price _ (energy h v _ - energy h v _)
      rw [sub_self]
      exact Price.zero
  exact ⟨(trial_fit _ ee.1).tie (tie.mono (show _ ≤ (z).year.cap by price_tail [])),
    fun a => (trial_fit _ (ee.2 a)).tie (tie.mono (show _ ≤ (z).year.cap by price_tail []))⟩
end Resource
end

/-! On a disk the whole wake is vacuous. -/

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem empty [ArcTheory] (b : Fabric) (h : hall.ann.orient = 1) :
    ∃ g heat, Proposal g heat := by
  have no (x) (hx : x ∈ wake) : False :=
    let ⟨q,hq,e⟩ := b.ready.ann.onto (b.ready.tube hx.1)
    hx.2 ⟨q,hq,e,.inl h⟩
  refine ⟨base 0, 0, b, ⟨0,fix_zero,rfl⟩,
    ⟨.zero aperture_pos.le, ⟨?_,?_⟩,?_,?_⟩,
    fun _ _ _ => Price.zero, fun _ _ _ _ => rfl,
    fun _ _ _ hx => (no _ (reaches (into hx))).elim⟩ <;>
    repeat' (intro; try rfl)

end

/-! ## Selection

Select the pair satisfying the certificate. Existence remains a
separate obligation (`Tendered` rigorously justifies the selection).
-/

private noncomputable def pick [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Bed × Plate.Family K := Classical.epsilon fun p => Proposal p.1 p.2

@[instance_reducible, no_expose] def makeCapeHands : CapeHands where
  g := pick.1
  heat := pick.2

attribute [local instance] makeCapeHands in
theorem chosen (exists_proposal : ∀ [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand],
    ∃ g heat, Proposal g heat) : Tendered where
  proposal := Classical.epsilon_spec (p := fun gh : Bed × Plate.Family K => Proposal gh.1 gh.2) (by
    obtain ⟨g,h,v⟩ := exists_proposal
    exact ⟨(g,h),v⟩)

variable [CapeHands] [Tendered]

theorem makeCape : Cape where
  gross := by
    intros
    obtain ⟨h,k,e⟩ := Tendered.proposal.metric
    rw [e]
    have g := Tendered.proposal.fabric.packed k
    exact { g with width := ⟨g.width.lifts, fun x => (g.width.hol x).mono (disc_anti (by price_tail []))⟩ }
  price v x := by
    obtain ⟨h,k,e⟩ := Tendered.proposal.metric
    rw [e, base, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
    exact (k.price _ _).mono (by price_tail [])
  edit := Tendered.proposal.edit
  paid := Tendered.proposal.paid
  zero := Tendered.proposal.upper_zero
  support v x hx := by
    obtain ⟨h,k,e⟩ := Tendered.proposal.metric
    have hz : h v x = 0 := by
      by_contra hn
      refine (k.support v x hn).2 ?_
      change Fuzzy (8.5 * (y).dial.a) (hall.level x)
      doors [hx, lengths]
    rw [e, base, Pi.add_apply, Pi.add_apply, hz, add_zero]

end D.Tail.Rise
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Tail.Rise.makeCapeHands
  SmoothBranching.ADS.Ext.D.Tail.Rise.makeCape

/-!
# Effective equation estimates in the angular wake

Divergence recovery and Lipschitz gain are needed for the renewal solver.
We transfer both estimates from its invoice.
-/

namespace D.Tail.Rise
open ZoomCalc Stage Silo Stage.Scenario Invoice Nebula Campaign.Smear
open Cal EE.Spot

section
variable [Zoom]

variable {g F : Bed} {w w' : ℝ} [ArcTheory]

private theorem regular (hg : UniformZ w (Function.uncurry g)) (v x) :
    HolAt (g v) x :=
  HolAt.comp (f := fun x => (v,x)) (g := Function.uncurry g) ⟨_, hg.hol (v,x)⟩ ((HolAt.const v).pair HolAt.id)

variable [Cal.ZoomTheory]

private theorem map_div (hg : UniformZ w (Function.uncurry g))
    (hf : UniformZ w' (Function.uncurry F)) (v x i) :
    Raw.div (Call.tint (g v)) (Call.tint (F v)) x i = KC.ofK (divDen (g v) (F v) x i) :=
  (scalarMap_algebraMap K KC).divDen_map
    (niceM_zoom.mpr (regular hg v x)) (niceM_zoom.mpr (regular hf v x)) i

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

private theorem gain : margin ≤ wage.gain := by
  change _ ≤ (z).year.spin
  price_tail []

variable [Cast] [TrayBed] [NomNow] [NomNext]
variable [T.Glide.Early] [RSky.Lamp] [Relay.Press] [T.Disk.Engine] [Geo.Widget]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [Foyer.Seal]
variable [Hand]

variable [Warden.LowTheory] [ArcTheory] [Cal.ZoomTheory]

private theorem Reading.excess (b : Fabric) {h} (r : Reading h) (v) :
    Call.tint (extras force h v) = (trial h).E v - Raw.E wage.Λ ((trial h).bed v) := by
  have d : Raw.E wage.Λ ((trial h).bed v) = Call.tint (bare hall.lam (base h) v) :=
    funext fun x => Raw.Plain.E_map hall.lam (regular (b.base_width r.fix) _ _) (b.health r.fix _ _).det_neg
  rw [d, ←r.real]
  exact funext fun x => Matrix.ext fun i j => KC.ofK_sub ..

variable [RawTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [G.Office] [Stave.Theory] [Guarantee] [Foyer.ReceiptTheory]
variable [TrayCoat] [TrayPlate]

variable [SkipTheory] [Peel.DirtyTheory]

theorem Resource.oracle [Press] (c : Resource) (b : Fabric) :
    Oracle force where
  start := c.start
  wx k v q d hd hx := ((c.read k).clad b.ready).wx v q hd (reaches hx) d
  symm k v x _ := ((c.read k).quote.symm v x).map _
  deck k := (c.read k).deck b
  lifts k := (c.read k).width.lifts.mono (Set.subset_univ _)
  lip kh kk p diff v x _ i j := by
    have r := c.read kh
    have s := c.read kk
    have d := (r.compare s v (diff v)).vac
    rw [← r.excess b, ← s.excess b] at d
    apply price_ofK_iff.mp
    rw [Matrix.sub_apply, KC.ofK_sub]
    exact (d x trivial i j).mono
      (min_le_min (show 20*(z).year.P 31 ≤ (z).year.cap by price_tail []) (add_le_add le_rfl gain))

  recovery {h} k v U p q sub wide tier est x hx i := by
    have t : Tier U q := ⟨sub,wide,tier⟩
    have r := c.read k
    have price : Raw.PriceOn U p ((trial h).E v) := by
      rw [← r.real]
      exact fun u hu j k => (est _ hu j k).ofK
    have answer := r.quote.invoice v
    have a := answer.div (c.purity answer.valid t)
      ((le_add_of_nonneg_right (mul_nonneg (by positivity) answer.ok.pos.le)).trans t.margin)
      price x hx i
    rw [← r.real] at a
    change Price _ (Raw.div (Call.tint (base h v)) _ x i) at a
    rw [map_div (b.base_width k) r.width] at a
    exact (price_ofK_iff.mp a).mono (min_le_min le_rfl (add_le_add le_rfl gain))

end D.Tail.Rise

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
