module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp.Temperature
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.View.Screen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# From currents to clearing

ADS `demit`. How current balances give equations for simultaneous
steering.

The compatible projection uses `Kiosk.compat`, say N, while dual
connector rotations use D = `Kiosk.dual`. We probe compatible rotations
for *currents*, scaled to respond (to leading order) as N on G inputs
modulo the steady part. We probe the dual ones for *flows*, scaled to
respond as identity on flow inputs.

We solve on all row coordinates, correcting even the current score to a
full identity leading response. When scores are solved we recover:
after applying N, currents constant up to high price. (We subtract at
slow angle zero rather than working mod the mean.) Hence both N and D
applied to weighted imaginary returns gain price, by the Ward identity
and pairing. Then so do returns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Balance

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc Spool ZoomCalc.TabOp Wave Pal Warp Function
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

structure Meter (f : Gateway) where
  J : Rail f → f.Glider → K → K
  jump : Rail f → f.Connector → K → K

abbrev Vec (f : Gateway) := f.Glider → K
abbrev Rows (f : Gateway) := f.Glider → K → K

def now (x : Rows f) (w : K) : Vec f := fun i => x i w

/-- Scale factors for reading responses. -/
def green (f : Gateway) := (cent f)⁻¹ * (pen f / lamp f ^ 2)
def red (f : Gateway) := 4⁻¹ * (pen f / wire f ^ 2)

namespace Meter
variable (m : Meter f)

def offset (x : WardRow f) (a : Rail f) (w : K) : Vec f :=
  green f • now (m.J a) w - mv f.compat (now x.2 w)

def score (x : WardRow f) (a : Rail f) : WardRow f :=
  (red f • m.jump a,
   fun i w => x.2 i w + (m.offset x a w i - m.offset x a 0 i))

def decoder (l : Launcher f) : Decoder f where
  cast := l.cast
  score := m.score

structure Regular : Prop where
  current {a : Rail f} : a.Funded → RoundRow f.c (m.J a)
  flow {a : Rail f} : a.Funded → RoundRow f.c (m.jump a)
  control {a} : Rail.Ready a →
    Hol (fun t => (m.J (a t), m.jump (a t))) (disc 0 0)

end Meter

variable {b : Pict.House} {u : Fan.Ash b.active} {q : Glider.Book f} {s : Sweep b f}

/-- Weighted imaginary returns (for pairing with rotation rows). -/
def image (s : Sweep b f) (q : Glider.Book f) (a : Rail f) (w : K) : Vec f :=
  fun j => 2 * q.mass j * (a.pin j w).re * (s.tails a j w).im

abbrev bonus (f : Gateway) (t : ℝ) := t + candle f + View.margin f

def diffs (x : Rows f) (w : K) : Vec f :=
  fun j => difZ (x j) w 1

/-- High price balances when returns themselves are small. -/
structure Paid (m : Meter f) (s : Sweep b f) (q : Glider.Book f) (a : Rail f) : Prop where
  current {t} : 0 ≤ t → t ≤ 42 * b.u → s.Earn a t → ∀ w,
    Price (bonus f t) (mv f.compat (image s q a w) + f.tilt • diffs (m.J a) w)
  flow {t} : 0 ≤ t → t ≤ 42 * b.u → s.Earn a t → ∀ w,
    Price (bonus f t) (mv f.dual (image s q a w) - fun i => m.jump a i w)

/-! ## Projection estimates and differentiation -/

theorem lifts_now {x : Rows f} (hx : RoundRow f.c x) (w) :
    Lifts (now x w) := hx.lifts.tabCol w

theorem N_id [GenericTheory] (v : f.Usable) {x : Vec f} (lx : Lifts x) :
    mv f.compat (mv f.compat x) = mv f.compat x := by
  have i := v.won.good
  rw [mv_mv i.lift_compat i.lift_compat lx, i.mm_compat]

theorem lifts_N [GenericTheory] (v : f.Usable) {x} (lx : Lifts x) : Lifts (mv f.compat x) :=
  v.won.good.lift_compat.tabMV lx

theorem price_N [GenericTheory] (v : f.Usable) {x} (lx : Lifts x)
    {p : ℝ} (hx : Price p x) :
    Price (p - 3 * f.c.circuitFee) (mv f.compat x) := by
  intro i
  have h := v.won.good
  exact (price_tabInt h.glider_cost ((h.lift_compat.tabRow i).mul lx)
    (fun j => (h.compat_price i j).mul (hx j))).mono (by linarith)

theorem recombine [GenericTheory] (v : f.Usable) {x} (lx : Lifts x)
    {p : ℝ} (hn : Price (p - 3 * f.c.circuitFee) (mv f.compat x)) (hd : Price p (mv f.dual x)) :
    Price (p - 3 * f.c.circuitFee) x := by
  have h := v.won.good
  rw [f.compat_eq, sub_mv, eye_mv, ← mv_mv h.lift_jump.tabTM h.lift_dual lx] at hn
  have hi : Price (p - 3 * f.c.circuitFee) (mv (tm f.jump) (mv f.dual x)) := fun i =>
    (price_tabInt h.ok.connections ((h.lift_jump.tabCol i).mul (h.lift_dual.tabMV lx))
      (fun j => (f.jump_price j i).mul (hd j))).mono (by
        linarith only [show 0 ≤ f.c.circuitFee by xpay f.c.y.pos []])
  simpa only [sub_add_cancel] using hn.add hi

theorem lifts_diffs [TransferTheory] [FilterTheory] {x : Rows f}
    (hx : RoundRow f.c x) (w) : Lifts (diffs x w) :=
  (hx.lifts.mono (Set.subset_univ _)).difZ_family (fun i _ => hx.hol i w) (.const w) (.const 1)

section

variable [GenericTheory] [IntegrationTheory]
variable (v : f.Usable)
include v

theorem hol_N {x : K → Vec f} (lx : ∀ w, Lifts (x w)) {U}
    (hx : ∀ i, Hol (fun w => x w i) U) (i) :
    Hol (fun w => mv f.compat (x w) i) U :=
  hol_integralZ (fun j _ => (Hol.const _).mul (hx j)) fun w _ =>
    Lifts.integrableZ ((v.won.good.lift_compat.tabRow i).mul (lx w)) _

variable [ArcTheory]

/-- Differentiating a projected row does not require frequency assumptions. -/
theorem diffs_price {x : Rows f} (hx : RoundRow f.c x) {p}
    (h : ∀ w, Price p (mv f.compat (now x w) - mv f.compat (now x 0))) (w) :
    Price (p - f.c.η) (mv f.compat (diffs x w)) := by
  intro i
  let g := fun w => mv f.compat (now x w) i
  have e : HasDifZ g w 1 (mv f.compat (diffs x w) i) := by
    refine (hasDifZ_integralZ_finite_hol (μ := tabZ f.Glider)
      (f := fun w j => f.compat i j * x j w)
      (fun j _ => (Hol.const _).mul (hx.hol j w)) (fun r _ =>
        ((v.won.good.lift_compat.tabRow i).mul (lifts_now hx r)).mono (Set.subset_univ _))
      ⟨_,fun _ h => h⟩ 1).congr_value (tabInt_congr fun j => ?_)
    exact (show HolAt (x j) w from ⟨_,hx.hol j w⟩).difZ_const_smul _ _
  have H : Hol g (disc f.c.η w) :=
    hol_N v (lifts_now hx) (fun j => hx.hol j w) i
  have k := (H.sub (.const (g 0))).price_difZ_disc (fun r _ => h r i)
    mem_disc_self Price.one
  rw [(e.sub (.const (g 0))).difZ] at k
  simpa using k

end

/-! ## Regularity for simultaneous iteration -/

namespace Meter.Regular

variable [GenericTheory] [IntegrationTheory]
variable {m : Meter f} (h : m.Regular) (v : f.Usable)
include h v

theorem offset {x} {a : Rail f} (hx : WardRow.Valid f x) (ha : a.Funded) :
    RoundRow f.c (tm (m.offset x a)) := by
  have j := h.current ha
  refine ⟨((LiftsOn.const (green f)).mul j.lifts).sub
    (v.won.good.lift_compat.tabMVFam hx.current.lifts.tabTM).tabTM, fun i w =>
      ((Hol.const (green f)).mul (j.hol i w)).sub
        (hol_N v (lifts_now hx.current) (fun i => hx.current.hol i w) i), ?_⟩
  intro _ t i w
  unfold tm Meter.offset now
  simp only [j.deck t, hx.current.deck t]

theorem score {x} {a : Rail f} (hx : WardRow.Valid f x) (ha : a.Funded) :
    WardRow.Valid f (m.score x a) := by
  have p := h.flow ha
  have j := h.offset v hx ha
  refine ⟨⟨(LiftsOn.const (red f)).mul p.lifts, fun i w =>
    (Hol.const (red f)).mul (p.hol i w), fun t i w => congrArg (red f * ·) (p.deck t i w)⟩,
    hx.current.lifts.add (j.lifts.sub (LiftsOn.id.fst.post (j.lifts.tabCol 0))),
    fun i w => (hx.current.hol i w).add ((j.hol i w).sub (.const _)), ?_⟩
  intro _ t i w
  exact congrArg₂ (·+·) (hx.current.deck t i w) (congrArg (· - _) (j.deck t i w))

theorem arc {x a} (hx : WardRow.Path f x) (ha : Rail.Ready a) :
    Arc (fun t => m.score (x t) (a t)) := by
  suffices H : Hol (fun t => m.score (x t) (a t)) (disc 0 0) from
    H.arc .id fun t ht => by rw [mem_disc, sub_zero]; exact ht
  have c := h.control ha
  have e (i w) : Hol (fun t => m.offset (x t) (a t) w i) (disc 0 0) :=
    ((Hol.const (green f)).mul ((c.fst.apply i).apply w)).sub
      (hol_N v (fun t => lifts_now (hx.valid t).current w)
        (fun i => ((hx.hol 0).snd.apply i).apply w) i)
  refine Hol.pair ?_ ?_ <;> simp only [hol_pi_iff]
  · exact fun i w => (Hol.const (red f)).mul ((c.snd.apply i).apply w)
  · exact fun i w => (((hx.hol 0).snd.apply i).apply w).add ((e i w).sub (e i 0))

end Meter.Regular

/-! ## Resolution -/

theorem green_low (f : Gateway) : Low 0 (green f) := by
  have r : -(0.50001 * f.c.ω) + (f.c.ω - 2 * candle f) ≤ 0 := by xpay f.c.y.pos []
  unfold green cent pen
  zprice [lamp_exact f, r]

theorem red_low (f : Gateway) : Low 0 (red f) := by
  have r : f.c.ω - 2 * f.c.linkCash ≤ 0 := by xpay f.c.y.pos []
  unfold red pen wire
  zprice [r]

theorem tilt_price (v : f.c.Valid) : Price 0 f.tilt :=
  ((v.time.choose_spec.slow_price.mul v.unit_price).mul v.red_exact.price).mono
    (by xpay f.c.y.pos [])

theorem site (v : s.Valid u q) : Wake.Site f b u :=
  ⟨v.dusk.lawful, v.compat.chance, v.dusk.ash⟩

variable {x : WardRow f} {a : Rail f}

theorem lifts_image (v : s.Valid u q) (ha : a.Funded) (w) :
    Lifts (image s q a w) :=
  (((LiftsOn.const _).mul v.prepped.ok.pilot.lift_mass).mul
    ((LiftsOn.id.pair (.const w)).post ha.lift_pin).re).mul
      (((LiftsOn.const (0 : K)).pair (LiftsOn.id.pair (.const w))).post
        (v.walk ha.ready).lift_tails).im

theorem start (v : s.Valid u q) (ha : a.Funded) : s.Earn a 0 := by
  have h := (v.printed ha).ready
  have e : 0 ≤ minimum f := by unfold minimum; xpay f.c.y.pos []
  exact ⟨.sum (fun _ hd => (h.row (MI.mem_cap.mp hd)).pay.tail.mono e),
    .sum (fun _ hd => (h.row (MI.mem_cap.mp hd)).pay.knot.mono e)⟩

/-- A run in which real-primary, screen and meter scores are already solved. -/
structure Trial (u : Fan.Ash b.active) (s : Sweep b f) (q : Glider.Book f) (m : Meter f)
    (x : WardRow f) (a : Rail f) : Prop where
  setup : s.Valid u q
  regular : m.Regular
  rows : WardRow.Valid f x
  funded : a.Funded
  flat : FlatPin f a.pin
  paid : Paid m s q a
  solved : Price (100 * b.u) (m.score x a)
  real : Price (42 * b.u) (fun j v => (s.tails a j v).re)
  knots : Price (42 * b.u) (s.knots a)

namespace Trial
variable {m : Meter f} (h : Trial u s q m x a)
include h

theorem ok : f.Usable := h.setup.prepped.usable

theorem flow (w) :
    Price (100 * b.u) (fun i => m.jump a i w) := by
  intro i
  have p : Price (100 * b.u) (red f * m.jump a i w) := h.solved.fst i w
  simpa [(red_low f).ne_zero] using p.div (red_low f)

variable [GenericTheory] [IntegrationTheory]

/-- Projected current is very steady. -/
theorem steady (w) :
    Price (100 * b.u - 3 * f.c.circuitFee)
      (mv f.compat (now (m.J a) w) - mv f.compat (now (m.J a) 0)) := by
  let z := now (m.score x a).2
  have l r := lifts_now (h.regular.score h.ok h.rows h.funded).current r
  have p r := price_N h.ok (l r)
    (show Price (100 * b.u) (z r) from fun i => h.solved.snd i r)
  have e r : mv f.compat (z r) =
      green f • mv f.compat (now (m.J a) r) - mv f.compat (m.offset x a 0) := by
    change mv f.compat (now x.2 r + (m.offset x a r - _)) = _
    rw [Meter.offset, mv_add, mv_sub, mv_sub, mv_smul,
      N_id h.ok (lifts_now h.rows.current r)]
    abel
  have d := (p w).sub (p 0)
  rw [e w, e 0, sub_sub_sub_cancel_right, ← smul_sub] at d
  simpa only [neg_zero, zero_add, inv_smul_smul₀ (green_low f).ne_zero] using
    (green_low f).inv.smul d

variable [TransferTheory] [FilterTheory] [ArcTheory]

theorem bonus_price {t} (ht : 0 ≤ t) (cap : t ≤ 42 * b.u) (e : s.Earn a t) (w) :
    Price (bonus f t - 3 * f.c.circuitFee) (image s q a w) := by
  have k := h.regular.current h.funded
  have l := lifts_image h.setup h.funded w
  have unit := (site h.setup).unit
  have k₁ : candle f + View.margin f + f.c.η ≤ 58*b.u := by xpay f.c.y.pos [unit]
  have k₂ : 0 ≤ f.c.η := by xpay f.c.y.pos []
  apply recombine h.ok l
  · -- Apply N to the current balance. N²=N, and the derivative now
    -- only tests the projected current.
    have d := price_N h.ok (x := mv f.compat (image s q a w) + f.tilt • diffs (m.J a) w)
      ((lifts_N h.ok l).add ((LiftsOn.const f.tilt).smul (lifts_diffs k w)))
      (h.paid.current ht cap e w)
    rw [mv_add, mv_smul, N_id h.ok l] at d
    have p := (tilt_price h.ok.valid).smul (diffs_price h.ok k h.steady w)
    simpa using d.sub (p.mono (by unfold bonus; linarith only [k₁,k₂,cap]))
  · simpa using (h.paid.flow ht cap e w).add
      ((h.flow w).mono (by unfold bonus; linarith only [k₁,k₂,cap]))

theorem advance {t t'} (ht : 0 ≤ t) (cap : t ≤ 42 * b.u) (e : s.Earn a t)
    (cap' : t' ≤ 42 * b.u) (next : t' ≤ t + View.margin f / 2) :
    s.Earn a t' := by
  refine ⟨fun j w => ⟨(h.real j w).mono cap', ?_⟩, h.knots.mono cap'⟩
  have low : Low (100 * f.c.ω + candle f) (2 * q.mass j * (a.pin j w).re) := by
    zprice [flat_exact h.flat j w,
      Chance.Valid.low_pos (h.setup.prepped.ok.pilot.column j).normalization]
  have p := (h.bonus_price ht cap e w j).div low
  rw [image, mul_div_cancel_left₀ _ low.ne_zero] at p
  refine p.mono (next.trans ?_)
  unfold bonus
  linarith only [show 3*f.c.circuitFee + 100*f.c.ω ≤ View.margin f / 2 by xpay f.c.y.pos []]

theorem clear : s.Earn a (42 * b.u) := by
  let m := View.margin f / 2
  have pm : 0 < m := by unfold m; xpay f.c.y.pos []
  have pos : 0 ≤ 42 * b.u := mul_nonneg (by norm_num) (site h.setup).unit_pos.le
  have run (n : ℕ) : s.Earn a (min (42 * b.u) (n * m)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, min_eq_right pos]
      exact start h.setup h.funded
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine h.advance (le_min pos (by positivity)) (min_le_left ..) ih (min_le_left ..) ?_
      rw [← min_add_add_right]
      exact min_le_min (le_add_of_nonneg_right pm.le) le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (42 * b.u / m)
  simpa only [min_eq_left ((div_le_iff₀ pm).mp hn.le)] using run n

end Trial

/-!
## Reading one sweep

Below, the hypotheses we need relating *any* probe with the given
spectral action to:

* the bands, for leading quadratic questions;
* the split images of imaginary returns, for high price recovery.

Probe laws from the action are used separately.
-/

def charge (r : Rate f) (z : K) (i : f.Inside) :=
  (r.score z).e (.inr i)

/-- Metric along a constant walk. -/
abbrev field (s : Sweep b f) (a) :=
  Wake.g f b s.slate (s.y (fun _ => a)) 0

abbrev bill (s : Sweep b f) (a) :=
  Wake.r f b s.slate (s.y (fun _ => a)) 0

abbrev Earn (s : Sweep b f) (a) :=
  Wake.Earn f b s.slate (s.y (fun _ => a))

theorem earn (v : s.Valid u q) (ha : a.Funded) {t} (ht : 0 ≤ t) (cap : t ≤ 42*b.u)
    (e : s.Earn a t) :
    Earn s a (t - Sweep.tax f) :=
  fun k X h => (v.walk ha.ready).earn ht cap (fun _ => e) k X ((site v).roi h)

abbrev Worker (s : Sweep b f) (a) (r : Rate f) (z : K) :=
  Velocity r z (field s a)

def test (s : Sweep b f) (a) (h : Spot → KM) (i) (w : K) :=
  (f.area (f.shoal i) (f.deep i) (fun u => EE.pair (bill s a u) (h u)) w).re

abbrev Share (f : Gateway) := Part → K → Vec f

structure Sample (s : Sweep b f) (q : Glider.Book f) (a : Rail f) (share : Share f) : Prop where
  wide : View.Wide f (field s a)
  gold {r : Rate f} {z h} : r.Valid → Worker s a r z h →
    Gold f (View.jet (field s a)) (View.jet h) q (r.rel z) a.pin
  red {r : Rate f} {z h} : r.Valid → Worker s a r z h →
    Red f (View.jet (field s a)) (View.jet h) (charge r z) a.trace
  whole (w) : share none w = image s q a w
  both (w) : share (some .wire) w + share (some .gate) w = share none w
  pairing {t} : 0 ≤ t → t ≤ 42*b.u → s.Earn a t →
    ∀ {r : Rate f} {z h}, r.Valid → Worker s a r z h → ∀ w,
    Price (bonus f t) (test s a h r.part w - dot (r.rel z) (share r.part w))

def Samples (s : Sweep b f) (q : Glider.Book f) : Prop :=
  Bright f q → ∀ {a : Rail f}, a.Funded → FlatPin f a.pin →
    Price (f.c.linkCash - 0.001 * f.c.ω) a.trace → ∃ sh, Sample s q a sh

theorem worker_wide {r : Rate f} {z g h} (v : Velocity r z g h) :
    View.Wide f h :=
  v.wide.mono (by xpay f.c.y.pos [])

theorem boundary_eq [ArcTheory] {g h} (hg : View.Wide f g) (hh : View.Wide f h)
    (i) {z : Spot} (hz : depth z ∈ f.fore) :
    B g h i z = Pal.boundary (View.jet g z) (View.jet h z) i := by
  have dm {g} (hg : View.Wide f g) :
      EE.Spot.dm (View.field z g) z.2.2 = (View.jet g z).2 := by
    funext i
    ext j k : 1
    have t : HolAt (View.field z g) z.2.2 := ⟨_,View.hol_field hg hz⟩
    exact (((t.hasDifZ (Pi.single i 1)).rowM j).apply k).difZ
  rw [Pal.boundary, ← dm hg, ← dm hh]
  rfl

/-! ## Combining with a verdict -/

structure Good (r : Rate f) (z : K) (h : Spot → KM) (s : Sweep b f) (a : Rail f)
    (Flow J : K → K) : Prop extends Verdict r b.u (field s a) (bill s a) h Flow J (Earn s a) where
  valid : r.Valid
  worker : Worker s a r z h

abbrev gain (f : Gateway) := f.c.ω * 1e-12

namespace Good

variable {sh : Share f} {r : Rate f} {z h Flow J}
variable (v : Good r z h s a Flow J) (S : Sample s q a sh)
include v S

section High
variable (base : s.Valid u q)
include base

omit v S in
theorem bonus_cap {t} (cap : t ≤ 42*b.u) :
    bonus f t ≤ 43 * b.u := by
  have k : candle f + View.margin f ≤ b.u := by xpay f.c.y.pos [(site base).unit]
  unfold bonus
  linarith only [cap,k]

theorem pairing {t} (ht : 0 ≤ t) (cap : t ≤ 42*b.u) (e : s.Earn a t) (w) :
    Price (bonus f t) (Flow w - dot (r.rel z) (sh r.part w)) :=
  (v.formula w).mono ((bonus_cap base cap).trans (by linarith only [(site base).unit_pos]))
    |>.sub_trans (S.pairing ht cap e v.valid v.worker w)

theorem recovery (ha : a.Funded) (p : r.part = none)
    {t} (ht : 0 ≤ t) (cap : t ≤ 42*b.u) (e : s.Earn a t) (w) :
    Price (bonus f t) (dot (r.rel z) (image s q a w) + f.tilt * difZ J w 1) := by
  have h₀ : t - Sweep.tax f ≤ t :=
    sub_le_self _ (by xpay f.c.y.pos [])
  have m := v.compatible p _ (earn base ha ht cap e) (h₀.trans cap) w
  have k : bonus f t ≤ t - Sweep.tax f + (f.c.f * f.c.m.v 236) / 2 := by
    have r : Sweep.tax f + candle f + View.margin f ≤ (f.c.f * f.c.m.v 236) / 2 := by
      xpay f.c.y.pos []
    unfold bonus; linarith only [r]
  have n := m.mono (le_min ((bonus_cap base cap).trans
    (by linarith only [(site base).unit_pos])) k)
  have g := v.pairing S base ht cap e w
  rw [p, S.whole] at g
  convert n.sub g using 1
  ring

end High

section Leading

variable [ArcTheory]
variable {t : f.Glider → K} (P : Paints f q t x a.pin a.trace)
include P

theorem leadG (p : r.part = none) :
    ∃ c, ∀ w, Price (gain f) ((green f * J w - dot (r.rel z) (now x.2 w)) - c) := by
  obtain ⟨k,vk⟩ := v.current p
  let m := dot (r.rel z) t
  refine ⟨green f * k + (cent f)⁻¹ * m, fun w => ?_⟩
  have e := vk w
  rw [f.area_congr (k := fun z => boundary (View.jet (field s a) z) (View.jet h z) 0)
    (fun z hz => boundary_eq S.wide (worker_wide v.worker) 0
      (f.in_fore (by rwa [← Set.uIcc_of_le f.foreshore_headland])))] at e
  have s₀ : Price (f.c.ω - 2 * candle f) (pen f / lamp f ^ 2) := by zprice [lamp_exact f]
  have k₀ := s₀.mul e
  rw [mul_sub] at k₀
  have p₀ := Price.sub_trans (k₀.mono (by xpay f.c.y.pos []))
    (P.time (S.gold v.valid v.worker) w)
  have u : Low (0.50001 * f.c.ω) (cent f) := by zprice []
  rw [show tintG f t (r.rel z) x w = dot (r.rel z) (t + cent f • now x.2 w) by rfl,
    dot_add, dot_smul] at p₀
  convert (u.inv.mul p₀).mono (show gain f ≤ _ by xpay f.c.y.pos []) using 1
  rw [mul_sub, mul_add, inv_mul_cancel_left₀ u.ne_zero]
  unfold green m
  ring

theorem leadE {i} (p : r.part = some i) (w) :
    Price (0.001 * f.c.ω)
      (pen f / wire f ^ 2 * Flow w - Warp.sign i * tintE f (charge r z) x w) := by
  have e := v.jump p w
  rw [f.mean_congr (k := fun z => boundary (View.jet (field s a) z) (View.jet h z) 2)
    (fun z hz => boundary_eq S.wide (worker_wide v.worker) 2
      (by rw [show depth z = f.center from hz]; exact f.center_fore))] at e
  have s₀ : Price (f.c.ω - 2 * f.c.linkCash) (pen f / wire f ^ 2) := by unfold wire; zprice []
  have k := s₀.mul e
  rw [mul_sub, mul_left_comm _ (Warp.sign i)] at k
  have j : Price 0 (Warp.sign i) := by cases i; exact .one; exact Price.one.neg
  have g := j.mul (P.radial (S.red v.valid v.worker) w)
  rw [zero_add, Pi.sub_apply, mul_sub] at g
  exact (k.mono (by xpay f.c.y.pos [])).sub_trans g

end Leading

end Good

/-! ## Reading across a connector -/

variable {g : f.Scroll f.Connector}

open Classical in
theorem jump_charge [GenericTheory] (v : f.Usable) (k : g.Plays f.dual 0) (i j d) :
    charge (Rate.dual f g .wire) (g.coord i) (j,d) -
    charge (Rate.dual f g .gate) (g.coord i) (j,d)
    = if i = j then 1 else 0 := by
  have e := f.jump_dot (g.rel (g.coord i)) j
  refine e.symm.trans ?_
  rw [k.rel, dot_comm]
  exact v.won.good.dual_jump i j

open Classical in
theorem jump_tint [GenericTheory] (v : f.Usable) (k : g.Plays f.dual 0) (i x w) :
    tintE f (charge (Rate.dual f g .wire) (g.coord i)) x w -
    tintE f (charge (Rate.dual f g .gate) (g.coord i)) x w = 4 * x.1 i w := by
  unfold tintE
  simp only [← integralZ_sub, ← sub_mul]
  rw [tabInt_finset {(i,false), (i,true)}]
  · simp [jump_charge v k, Pal.sign]
    ring
  · rintro ⟨j,d⟩ n
    have ne : i ≠ j := by rintro rfl; cases d <;> simp at n
    simp [jump_charge v k, ne]

/-! ## Assembling temperatures -/

def Serves (s : Sweep b f) (r : Rate f) (T : Temperature f) :=
  ∀ ⦃a⦄, Rail.Ready a → T.Law r b.u a
    (Wake.g f b s.slate (s.y a)) (Wake.r f b s.slate (s.y a)) (Wake.Earn f b s.slate (s.y a))

def Service (s : Sweep b f) :=
  ∀ {r : Rate f}, r.Valid → ∃ T, Serves s r T

theorem Serves.good {r T} (h : Serves s r T) (ok : r.Valid)
    (ha : a.Funded) (z) :
    Good r z (T.V z a) s a (T.Flow z a) (T.J z a) :=
  ⟨(h ha.ready).verdict z 0, ok, (h ha.ready).velocity z 0⟩

structure Collector (f : Gateway) where
  l : Launcher f
  glide : f.Scroll f.Glider
  current : Temperature f
  link : f.Scroll f.Connector
  flow : HalfBelt → Temperature f

namespace Collector
variable (c : Collector f)

def meter : Meter f where
  J a i := c.current.J (c.glide.coord i) a
  jump a i := (c.flow .wire).Flow (c.link.coord i) a + (c.flow .gate).Flow (c.link.coord i) a

def decoder := c.meter.decoder c.l

abbrev r := Rate.compat f c.glide
abbrev rr := Rate.dual f c.link

structure Valid (u : Fan.Ash b.active) (s : Sweep b f) (q : Glider.Book f) : Prop where
  setup : s.Valid u q
  samples : Samples s q
  launch : c.l.Valid q
  glide : c.glide.Plays f.compat f.axial
  link : c.link.Plays f.dual 0
  r : c.r.Valid
  rr (i) : (c.rr i).Valid
  current : Serves s c.r c.current
  flow (i) : Serves s (c.rr i) (c.flow i)

namespace Valid
variable {c} (h : c.Valid u s q)
include h

theorem ok : f.Usable := h.setup.prepped.usable

theorem regular : c.meter.Regular where
  current ha :=
    let j := (h.current ha.ready).cool_J
    ⟨((LiftsOn.id.fst.post h.glide.coord).pair ((LiftsOn.const 0).pair LiftsOn.id.snd)).post j.lifts,
      fun _ _ => j.slow _ 0 _, fun t _ _ => j.period _ 0 _ t⟩
  flow {a} ha := by
    have k (d) := (h.flow d ha.ready).cool_Flow
    have m (d) : Lifts (fun z : _ × _ => (c.flow d).Flow (c.link.coord z.1) a z.2) :=
      ((LiftsOn.id.fst.post h.link.coord).pair ((LiftsOn.const 0).pair LiftsOn.id.snd)).post
        (k d).lifts
    exact ⟨(m .wire).add (m .gate), fun _ _ =>
      ((k .wire).slow _ 0 _).add ((k .gate).slow _ 0 _), fun t _ _ =>
        congrArg₂ (·+·) ((k .wire).period _ 0 _ t) ((k .gate).period _ 0 _ t)⟩
  control ha := by
    refine Hol.pair ?_ ?_ <;> simp only [hol_pi_iff]
    · exact fun _ _ => (h.current ha).cool_J.ctrl ..
    · exact fun _ _ => ((h.flow .wire ha).cool_Flow.ctrl ..).add
        ((h.flow .gate ha).cool_Flow.ctrl ..)

theorem paid (ha : a.Funded) {sh} (S : Sample s q a sh) :
    Paid c.meter s q a where
  current ht cap e w i := by
    have k := (h.current.good h.r ha (c.glide.coord i)).recovery S h.setup ha rfl ht cap e w
    rwa [show c.r.rel _ = _ from h.glide.rel i] at k
  flow {t} ht cap e w i := by
    have k (d) : Price (bonus f t) ((c.flow d).Flow (c.link.coord i) a w -
        dot (f.dual i) (sh (some d) w)) := by
      rw [← h.link.rel]
      exact ((h.flow d).good (h.rr d) ha _).pairing S h.setup ht cap e w
    have p := (k .wire).add (k .gate)
    rw [sub_add_sub_comm, ← dot_add, S.both, S.whole] at p
    exact p.sub_symm

theorem sampled (hx : WardRow.Valid f x) (hx' : Price 0 x)
    (ha : a.Funded) (m : c.decoder.Match x a) :
    FlatPin f a.pin ∧ Paints f q c.l.pedestal x a.pin a.trace ∧ ∃ sh, Sample s q a sh := by
  have p : FlatPin f a.pin := m.1.symm ▸ h.launch.pin hx hx'
  have P : Paints f q c.l.pedestal x a.pin a.trace :=
    m.1.symm ▸ m.2.symm ▸ h.launch.paints hx hx'
  exact ⟨p, P, h.samples h.launch.bright ha p P.sharp⟩

variable [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem decoder : c.decoder.Valid where
  cast := h.launch.cast
  pin := h.launch.pin
  score hx _ ha _ := h.regular.score h.ok hx ha
  arc hx ha _ := h.regular.arc h.ok hx ha
  identity {x a} hx hx' ha m := by
    obtain ⟨-, P, sh, S⟩ := h.sampled hx hx' ha m
    constructor
    · -- Dual score; leading terms give the jump.
      intro i w
      have k d := ((h.flow d).good (h.rr d) ha (c.link.coord i)).leadE S P rfl w
      have p := (k .wire).add (k .gate)
      rw [sub_add_sub_comm, ← mul_add] at p
      simp only [Warp.sign, neg_mul, one_mul, ← sub_eq_add_neg] at p
      rw [jump_tint h.ok h.link] at p
      have n := (show Price 0 (4⁻¹ : K) by zprice []).mul p
      rw [mul_sub, inv_mul_cancel_left₀ (by norm_num : (4 : K) ≠ 0),
        ← mul_assoc (4⁻¹ : K)] at n
      exact n.mono (show gain f ≤ _ by xpay f.c.y.pos [])
    · -- Current score; the offset only sees the error.
      intro i w
      obtain ⟨t,k⟩ := (h.current.good h.r ha (c.glide.coord i)).leadG S P rfl
      rw [show c.r.rel _ = _ from h.glide.rel i] at k
      change Price (gain f) (x.2 i w + (c.meter.offset x a w i - _) - _)
      rw [add_sub_cancel_left]
      exact (k w).sub_trans (k 0).sub_symm

end Valid
end Collector

theorem recovery [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] [FourierTheory] [SW.Theory] [Geo.MeridianTheory]
    (v : s.Valid u q) (service : Service s) (samples : Samples s q) :
    ∃ D : Decoder f, D.Valid ∧ ∀ {x} {a : Rail f},
      WardRow.Valid f x → Price 0 x → a.Funded → D.Match x a →
      Price (100 * b.u) (D.score x a) →
      Price (42 * b.u) (fun j w => (s.tails a j w).re) →
      Price (42 * b.u) (s.knots a) →
      s.Earn a (42 * b.u) := by
  have k := v.prepped.usable
  obtain ⟨l,hl⟩ := launch v
  obtain ⟨glide,hg,hg'⟩ := k.won.good.compat_scroll k.valid
  obtain ⟨link,hd,hd'⟩ := k.won.good.dual_scroll
  have g := Rate.Valid.compat _ hg hg'
  have r i := Rate.Valid.dual _ i hd hd'
  obtain ⟨current,hj⟩ := service g
  choose flow hf using fun i => service (r i)
  let c : Collector f := ⟨l,glide,current,link,flow⟩
  have h : c.Valid u s q := ⟨v,samples,hl,hg,hd,g,r,hj,hf⟩
  refine ⟨c.decoder, h.decoder, ?_⟩
  intro x a hx hx' ha m solved real knots
  obtain ⟨flat,-,sh,S⟩ := h.sampled hx hx' ha m
  have t : Trial u s q c.meter x a :=
    ⟨v,h.regular,hx,ha,flat,h.paid ha S,solved,real,knots⟩
  exact t.clear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Balance
