module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Recipes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Theory

/-!
# Emission polarization theorem: proof

This file prepares the shift for an emission kit (see `Polar.Recipes`)
and proves that the pressure law for those shifts gives
the required polarized tests. Compare the ADS demit
real screen lead.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-!
## Phase shift through a primary

Gauge shift (solo insertion) and net twist at a transaction.
The net twist uses the cubic pole cancellation, hence can be priced
at par regardless of the length that will be inserted.
-/

section
open ZoomCalc Spool Stress Glider EE

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

open scoped ComplexConjugate
local notation "ε" => f.c.gleamFee
local notation "A" => acuity f.c

/-- Prepared shift. -/
structure Clear (q : Book f) (g : Glass f) : Prop where
  price {τ z} : market f τ z → ∀ j, Price 0 (g.psi τ j z)
  nil {τ z} {j : f.Glider} :
    market f τ z → ¬ Color f j.1 z → g.psi τ j z = 0
  tw {τ z} {j : f.Glider} {s} :
    market f τ z → Color f j.1 z → Near f z (point f j.1 s) →
    Couple A 0 (KC.I * g.psi τ j z) (spark q τ s j * streak q j s z.2.1)

theorem wave_nil {q : Book f} (h : q.Pilot) {z} {j : f.Glider}
    (n : ¬ Color f j.1 z) : q.wave j z.2 = 0 :=
  by_contra fun e => n ((h.column j).core (.inl e))

theorem patch_wide {z} : WideZ (patch f z) := Road.hood_wide ..

theorem off_color (u : f.Usable) {s z z'} (n : ¬ Color f s z) (g : z' ∈ patch f z) :
    ¬ Color f s z' :=
  fun c => n (c.move u (patch_back u g))

namespace Shift
section

variable (q : Book f) (a : f.Glider → Rhythm)

def prefactor (f : Gateway) : KC :=
  mon (-f.c.ω) * dropFee f * ((f.c.dSlope : KC)^3)⁻¹

def beat (a : f.Glider → Rhythm) (j : f.Glider) (z : Place) : KC :=
  a j (f.c.slowAngle z.1)

/-- Drive a solo shift from the leading primary wave; the rest
is negligible even in the residual. -/
def force (l : f.Leaf) (j : f.Glider) (z : Place) : KC :=
  prefactor f * beat a j z * pair (q.wave j z.2) (dyad f l z)

def iterate (l : f.Leaf) (j : f.Glider) : ℕ → Drift.Page :=
  Drift.iterate f.c (baton f true l) (symbol (.det j) true l) (force q a l j)

def glass (n : ℕ) : Glass f where
  solo
  | true, l, j => iterate q a l j (n+1)
  | false, l, j => fun z => conj (iterate q a l j (n+1) z)

end

abbrev feed (c : Chance) := -c.ω - 3 * c.dWidth
abbrev floor (c : Chance) := -c.ω + c.gleamFee

theorem twice (f : Gateway) :
    2 * prefactor f = f.c.brass * (f.c.primer : KC) := by
  unfold Chance.primer prefactor dropFee
  push_cast
  rw [mul_comm (f.c.brass : KC) (_^3), ← div_div, mul_div_cancel₀ _ (ExactPrice.mon _).ofK.low.ne_zero]
  ring

theorem primer_price (c : Chance) : Price 0 c.primer := by
  have h := ((Price.mon c.twistFee).mul (Price.mon (-c.ω))).div
    ((ExactPrice.mon (-(c.ω * ADS.c 25))).mul ((ExactPrice.mon c.dWidth).pow 3)).low
  exact h.mono (by xpay c.y.pos [])

variable {z : Place} {l : f.Leaf} {j : f.Glider} {τ : f.Txn}
variable {q : Book f} {a : f.Glider → Rhythm} {y : Primes f}
variable (u : f.Usable) (h : q.Pilot) (pin : Pin q a y)

include pin in
theorem beat_price (j z) : Couple A 0 (a j z) 1 :=
  Couple.of_right Price.one ((pin.flat ..).mono (by xpay f.c.y.pos [])) (acuity_pos _).le

include u pin in
theorem beat_hol (j) : Hol (beat a j) (patch f z) := by
  apply ((pin.beats j).regular.hol (f.c.slowAngle z.1)).comp
    (Hol.id.fst.snd.add ((Hol.const f.c.y.time.slow).mul Hol.id.fst.fst))
  intro x g
  obtain ⟨_, t⟩ := u.valid.time
  have b : Price 0 f.c.y.time.slow := t.slow_price.mono (by xpay f.c.y.pos [])
  have m := mem_disc.mp g.1
  apply mem_disc.mpr
  unfold Chance.slowAngle
  rw [add_sub_add_comm, ← mul_sub]
  exact m.snd.add ((b.mul_high m.fst).mono (zero_add _).ge)

include u h

theorem quiet (nc : ¬ Color f j.1 z) (x) (g : x ∈ patch f z) : force q a l j x = 0 := by
  rw [force, wave_nil h (off_color u nc g), zero_pair, mul_zero]

theorem nil (nc : ¬ Color f j.1 z) (n) :
    ∀ x ∈ patch f z, iterate q a l j n x = 0 :=
  Drift.iterate_quiet patch_wide (quiet u h nc) n

include pin

theorem force_hol (p : Pawn f l z) (j) :
    Hol (force q a l j) (patch f z) := by
  have b := ((h.column j).glow.hol p.act.1).mono Road.hood_anti
  have w := p.wide u true
  unfold force pair
  exact ((Hol.const _).mul (beat_hol u pin j)).mul
    (Hol.sum fun i _ => Hol.sum fun k _ =>
      ((b.apply i).apply k).mul ((w.apply i).mul (w.apply k)))

abbrev region (f : Gateway) (l : f.Leaf) := {x : f.Glider × Place | Pawn f l x.2}

theorem lift_force (l) : LiftsOn (Function.uncurry (force q a l)) (region f l) := by
  let t := LiftsOn.id (U := region f l)
  have b := (t.fst.pair t.snd.snd).post h.lift_wave
  have w := (lift_baton u true l).comp t.snd (fun _ g => g)
  unfold Function.uncurry force pair
  refine ((LiftsOn.const _).mul ?_).mul (LiftsOn.sum fun i _ => LiftsOn.sum fun k _ =>
    ((b.apply i).apply k).mul ((w.apply i).mul (w.apply k)))
  exact (t.fst.pair (t.snd.fst.snd.add ((LiftsOn.const _).mul t.snd.fst.fst))).post pin.lifts

variable [Geo.MeridianTheory]

theorem force_price (p : Pawn f l z) (j) :
    Price (feed f.c) (force q a l j z) := by
  have pref := (((ExactPrice.mon (-f.c.ω)).ofK.mul (drop_exact f).ofK).mul
    ((ExactPrice.mon f.c.dWidth).ofK.pow 3).inv).price
  exact ((pref.mul (beat_price pin j (f.c.slowAngle z.1)).left).mul
    (Pole.price_pair (wave_price u.geometry h j z.2) (dyad_price u p))).mono
      (by xpay f.c.y.pos [])

theorem drive (p : Pawn f l z) (j) :
    Price (0.5 * priceKey f)
      (2 * force q a l j z - f.c.brass * pair (y true j z) (dyad f l z)) := by
  let b := f.c.primer • a j
  have pc : Price 0 b := fun s =>
    ((primer_price f.c).smul (beat_price pin j s).left).mono (zero_add _).ge
  have s := pin.beats j
  have beats : Beats f.c b :=
    ⟨⟨(LiftsOn.const _).smul s.regular.lifts, fun x => (Hol.const _).smul (s.regular.hol x)⟩,
      fun g x => congrArg (f.c.primer • ·) (s.deck g x)⟩
  have g := ((h.slow j beats pc).wave z).sub_symm
  have cost := (Price.mon (-(f.c.ω * ADS.c 25))).ofK.mul (Pole.price_pair g (dyad_price u p))
  rw [sub_pair, smul_pair] at cost
  simp only [b, Pi.smul_apply, KC.smul_def] at cost
  rw [force, pin.wave, ← mul_assoc, ← mul_assoc, twice, mul_assoc (f.c.brass : KC) _ (beat a j z),
    mul_assoc (f.c.brass : KC), ← mul_sub]
  exact cost.mono (by unfold priceKey; xpay f.c.y.pos [])

variable [ArcTheory]

theorem zone (p : Pawn f l z) (c : Color f j.1 z) :
    Drift.Zone f.c (baton f true l) (patch f z) (haste f.c) (floor f.c) (feed f.c)
      (symbol (.det j) true l) (force q a l j) where
  wide := patch_wide
  vel := p.wide u true
  force := force_hol u h pin p j
  inverse := inverse_wide u (call_det u c) p
  low _ g := low_symbol u (call_det u (c.move u g)) (p.move u g) true
  source _ g := force_price u h pin (p.move u g) j
  speed := p.hurried u true
  gap := by xpay f.c.y.pos []

theorem hol (p : Pawn f l z) (j n) : Hol (iterate q a l j n) (patch f z) := by
  by_cases c : Color f j.1 z
  · exact (zone u h pin p c).hol n
  · exact (Hol.const 0).congr (fun x g => (nil u h c n x g).symm)

theorem price (p : Pawn f l z) (j n) :
    Price (-10 * f.c.ω) (iterate q a l j n z) := by
  by_cases c : Color f j.1 z
  · exact ((zone u h pin p c).price n z patch_self).mono (by xpay f.c.y.pos [])
  · rw [nil u h c n z patch_self]
    exact Price.zero

theorem lifts [TransferTheory] [FilterTheory] (l n) :
    LiftsOn (fun x => iterate q a l x.1 n x.2) (region f l) := by
  refine Drift.lift_iterate (c := f.c)
    (k := fun j => symbol (.det j) true l) (t := region f l) (v := fun _ => baton f true l)
    f.c.ω (floor f.c) ?_ (lift_symbol u l) (lift_force u h pin l) ?_ ?_ ?_ n
  · exact (lift_baton u true l).comp LiftsOn.id.snd (fun _ g => g)
  · intro j z p _ g
    change Pawn f l z at p
    exact p.move u (subdisc u p.act g)
  · intro j z p k
    change Pawn f l z at p
    exact (hol u h pin p j k).mono (subdisc u p.act)
  · intro j z p tiny k
    exact nil u h (fun c => (zone u h pin p c).low z patch_self tiny) k z patch_self

/-- Sufficient truncation. We need no uniformity of this order over
scale choices. -/
def Enough (f : Gateway) (n : ℕ) : Prop :=
  0.5 * priceKey f ≤ feed f.c + ((n+1 : ℕ) : ℝ) * (-haste f.c - floor f.c)

omit u h pin [ArcTheory] [Geo.MeridianTheory] in
theorem exists_enough (f : Gateway) : ∃ n, Enough f n := by
  have p : 0 < -haste f.c - floor f.c := by xpay f.c.y.pos []
  obtain ⟨n,g⟩ := exists_nat_gt ((0.5 * priceKey f - feed f.c) / (-haste f.c - floor f.c))
  exact ⟨n, sub_le_iff_le_add'.mp ((div_le_iff₀ p).mp (g.le.trans (by simp)))⟩

theorem shifted (p : Pawn f l z) {n} (e : Enough f n) (j) :
    Price (0.5 * priceKey f)
      (2 * along f true l (noteOf true j) (iterate q a l j (n+1)) z -
        f.c.brass * pair (y true j z) (dyad f l z)) := by
  refine Price.sub_trans ?_ (drive u h pin p j)
  rw [← mul_sub]
  refine ((Price.ofNat 2).mul ?_).mono (zero_add _).ge
  rw [show along .. = Drift.along .. from rfl, Drift.along_eq]
  by_cases c : Color f j.1 z
  · exact ((zone u h pin p c).residual (n+1) z patch_self).mono e
  · rw [Drift.drift_quiet patch_wide (nil u h c (n+1)) patch_self,
      nil u h c (n+1) z patch_self, quiet u h c z patch_self, mul_zero, add_zero, sub_self]
    exact Price.zero

/-! ### Net twist -/

omit u h pin [Geo.MeridianTheory] [ArcTheory] in
private theorem sum_source :
    KC.I * (∑ i, force q a (τ,i) j z / symbol (.det j) true (τ,i) z) =
      dropFee f * beat a j z * pair (q.wave j z.2) (offer (.det j) τ z) := by
  simp only [offer_eq, pair_smul, pair_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [symbol_eq, force, prefactor]
  have m : (mon (-f.c.ω) : KC) ≠ 0 := (ExactPrice.mon _).ofK.low.ne_zero
  simp only [mul_assoc (_ : KC)]
  rw [mul_div_mul_left _ _ m, ← mul_div_assoc, mul_div_mul_left _ _ KC.I_ne_zero]
  rw [div_eq_mul_inv, mul_assoc, mul_assoc, mul_assoc,
    mul_comm (pair _ _), mul_left_comm _ (beat _ _ _)]

theorem tw {s} (m : market f τ z) (c : Color f j.1 z)
    (b : Near f z (point f j.1 s)) (n) :
    Couple A 0 (KC.I * (glass q a n).psi τ j z) (spark q τ s j * streak q j s z.2.1) := by
  have k : Couple A 0 (KC.I * ∑ i, force q a (τ,i) j z / symbol (.det j) true (τ,i) z)
      (spark q τ s j * streak q j s z.2.1) := by
    rw [sum_source, spark]
    have cpl := ((Couple.refl (drop_exact f).ofK.price).mul
      (beat_price pin j (f.c.slowAngle z.1))).mul (peek_det u h m c b)
    rw [mul_one] at cpl
    rw [mul_assoc (dropFee f : KC) _ (streak ..), mul_assoc (third f τ : KC), mul_comm (flash _ _ _)]
    exact cpl.mono (by xpay f.c.y.pos [])
  refine Couple.trans (Couple.of_right k.left ?_ (acuity_pos _).le) k
  rw [← mul_sub, Glass.psi, Glass.twist, ← Finset.sum_sub_distrib]
  exact Price.I.mul (Price.sum fun i _ =>
    ((zone u h pin (market_pawn u m i) c).leading (fast u m true i) patch_self n).mono
      (by xpay f.c.y.pos []))

omit pin [ArcTheory] [Geo.MeridianTheory] in
theorem solo_nil (c : ¬ Color f j.1 z) (b n l) :
    (glass q a n).solo b l j z = 0 := by
  have v := nil (a := a) (l := l) u h c (n+1) z patch_self
  cases b
  · exact (congrArg (starRingEnd KC) v).trans (map_zero _)
  · exact v

theorem clear (n) : Clear q (glass q a n) := by
  have nil {τ z} {j : f.Glider} (nc : ¬ Color f j.1 z) :
      (glass q a n).psi τ j z = 0 := by
    unfold Glass.psi Glass.twist
    exact Finset.sum_eq_zero fun _ _ => solo_nil u h nc ..
  refine ⟨?_, fun _ => nil, fun m c s => tw u h pin m c s n⟩
  intro τ z m j
  by_cases c : Color f j.1 z
  · have b := (tw u h pin m (j := j) c (c.near u) n).left.div ExactPrice.I.low
    rw [sub_zero, mul_div_cancel_left₀ _ KC.I_ne_zero] at b
    exact b
  · rw [nil c]; exact Price.zero

/-! ### Conjugation -/

@[no_expose] private def mirror : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add _
  map_smul' b x := by
    change conj (b • x) = b • conj x
    simp only [KC.smul_def, map_mul, KC.conj_ofK]

omit u h pin [Geo.MeridianTheory] in
private theorem reflect_along {r : Place → KC} (w : HolAt r z) :
    along f true l (noteOf false j) (fun x => conj (r x)) z =
      conj (along f true l (noteOf true j) r z) := by
  have e : noteOf false j = -(noteOf true j) := by ext <;> simp [noteOf, orient]
  have d (i) : f.c.dp i (fun x => conj (r x)) z = conj (f.c.dp i r z) :=
    w.difZ_linear mirror _
  unfold along dotProduct
  rw [e, Road.momentum_neg, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Chance.der, d, baton]

theorem shield [TransferTheory] [FilterTheory] {n k} (e : Enough f n) (pos : 0 < k) :
    Shield (glass q a n) k y where
  lifts b l := by
    have g := (lifts u h pin l (n+1)).mono
      (show {x | active f x.2 ∧ portico f l x.2} ⊆ region f l from fun _ p => ⟨p.1,p.2⟩)
    cases b
    · exact g.conj
    · exact g
  hol ac r b j := by
    have g := hol u h pin ⟨ac,r⟩ j (n+1)
    cases b
    · exact g.linear mirror
    · exact g
  price ac r b j := by
    have g := price u h pin ⟨ac,r⟩ j (n+1)
    cases b
    · exact g.conj
    · exact g
  live {l z b j} _ _ nz := by
    have c : Color f j.1 z := by_contra fun g => nz (solo_nil u h g ..)
    exact Road.live_primary _ _ (by cases b <;> exact pos) (c.halo u)
  launch ac r d b j :=
    solo_nil u h (Pawn.lift_off u ⟨ac,r⟩ d) ..
  twist _ m b j := by
    have p := (clear u h pin n).price m j
    cases b
    · unfold Glass.psi Glass.twist at p
      have g := p.conj
      rw [map_sum] at g; exact g
    · exact p
  shift {l z} ac r b j := by
    rw [← pair_dyad]
    have p := shifted u h pin ⟨ac,r⟩ e j
    cases b
    · have g := (hol u h pin ⟨ac,r⟩ j (n+1)).atZ (patch_wide.near patch_self)
      rw [pin.neg, Pi.star_apply, star_dyad]
      have w := p.conj
      rw [map_sub, map_mul, map_mul, map_ofNat, KC.conj_ofK, ← reflect_along g] at w
      exact w
    · exact p

end Shift

theorem shielded [Geo.MeridianTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    (u : f.Usable) {q : Book f} (h : q.Pilot) {k a y} (pos : 0 < k) (pin : Pin q a y) :
    ∃ g, Shield g k y ∧ Clear q g :=
  let ⟨n,e⟩ := Shift.exists_enough f
  ⟨_, Shift.shield u h pin e pos, Shift.clear u h pin n⟩

end

/-!
## Recovering the hard stress from the return law

From the transaction stress identity and hard stress divergence, we
can read off the effective return. This is pointwise: even though
the hard stress is initially paid very coarsely, the phase pairing
dominates differentiation enough to bootstrap all the way. Off
payment we thus get negligible stress. At a payment there is just
enough margin to recover the grouped leading term (even for the
weak polarization).
-/

section
open ZoomCalc Spool Stress Glider EE

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

local notation "A" => acuity f.c
local notation "η" => f.c.η

/-- A transaction can contribute here. -/
structure Hit (t : Ticket f) (a : Bool) (τ : f.Txn) (z : Place) : Prop where
  pay : market f τ z
  matches' : t.Matches a τ
  color : Color f (booth t) z

theorem Hit.move (u : f.Usable) {t : Ticket f} {a τ z z'}
    (h : Hit t a τ z) (g : z' ∈ patch f z) : Hit t a τ z' :=
  ⟨market_move u h.pay g, h.matches', h.color.move u g⟩

/-- Transfer amount including twists and orientation sign. -/
def money (v : Bid f) (g : Glass f) (t : Ticket f) (z : Place) (a : Bool) (τ : f.Txn) :=
  (orient a : KC) * v.amount a τ z * t.xi g.psi a τ z

/-- Normalize a return stress. -/
def total (f : Gateway) (z : Place) (S : KM) :=
  (f.c.volume z * mon (rate f.c))⁻¹ • S

structure Plate (f : Gateway) (z : Place) (e : KM) : Prop where
  price : Price (-f.c.ω) e
  gain {τ} : market f τ z → ∀ i, Price (-10 * f.c.η) (pair e (dyad f (τ,i) z))

/-- Phase of a transaction. -/
def spiral (f : Gateway) (a : Bool) (τ : f.Txn) (z : Place) :=
  KC.phase (orient a * (f.whistle τ z.2.1 + f.ripple τ z.2))

theorem xi_det {g : Glass f} {j a τ z} (m : (Ticket.det j).Matches a τ) :
    (Ticket.det j).xi g.psi a τ z =
      spiral f a τ z * (orient a * (KC.I * g.psi τ j z)) := by
  rw [Ticket.xi, ite_eq_left m, mul_comm KC.I, mul_assoc (orient a : KC)]; rfl

theorem xi_emit {g : Glass f} {j n a τ z} (m : (Ticket.emit j n).Matches a τ) :
    (Ticket.emit j n).xi g.psi a τ z =
      spiral f a τ z *
        chorus f (f.port j) (n.val+1) (fun k => KC.I * g.psi τ k z) := by
  rw [Ticket.xi, ite_eq_left m]; rfl

omit [Request] [Design] [Forecast] in
theorem orient_price (a : Bool) : Price 0 (orient a : KC) := by
  simpa only [KC.ofK_intCast] using (orient_exact a).ofK.price

theorem total_eq (u : f.Usable) {z} (ac : active f z) (S : KM) :
    (f.c.volume z * mon (rate f.c)) • total f z S = S :=
  smul_inv_smul₀ ((volume_exact u ac).mul (ExactPrice.mon _).ofK).low.ne_zero _

namespace Pressure

/-- Leg unit. -/
def unit (f : Gateway) : KC :=
  mon f.c.ω * (f.c.dSlope : KC)^5

theorem unit_exact (f : Gateway) : ExactPrice (f.c.ω + 5 * f.c.dWidth) (unit f) := by
  simpa only [unit, Chance.dSlope, Nat.cast_ofNat] using
    (ExactPrice.mon f.c.ω).ofK.mul ((ExactPrice.mon f.c.dWidth).ofK.pow 5)

omit [Request] [Design] [Forecast] in
private theorem power (n : ℕ) (r : ℝ) : mon (n * r) = mon r ^ n := by
  induction n with
  | zero => simp [mon_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, mon_add, ih, pow_succ]

theorem rate_bridge (f : Gateway) :
    (mon (rate f.c) : KC) = (f.c.brass : KC)^3 * unit f := by
  have e : rate f.c =
      (3 : ℕ) * (-(f.c.ω * ADS.c 25)) + (f.c.ω + (5 : ℕ) * f.c.dWidth) := by
    push_cast
    unfold rate
    ring
  rw [e, mon_add, power, mon_add, power, KC.ofK_mul, KC.ofK_mul, KC.ofK_pow, KC.ofK_pow]
  rfl

def atom (v : Bid f) (a : Bool) (l : f.Leaf) (z : Place) :=
  (unit f)⁻¹ * v.B a l z

def chunk (v : Bid f) (z : Place) (a : Bool) (τ : f.Txn) : KM :=
  ∑ i, atom v a (τ,i) z • dyad f (τ,i) z

def charge (v : Bid f) (g : Glass f) (t : Ticket f) (a : Bool) (τ : f.Txn) (z : Place) :=
  KC.I * (f.c.dSlope : KC)^2 * v.amount a τ z * t.xi g.psi a τ z

variable {q : Book f} {g : Glass f} {t : Ticket f} {launch : Launch f}
    {v : Bid f} {S : Place → KM}
variable (u : f.Usable) (b : Clear q g) (h : v.Law g t launch S)
variable {z : Place} {a : Bool} {τ : f.Txn}

include b

private theorem xi_price (w : Hit t a τ z) : Price 0 (t.xi g.psi a τ z) := by
  have r (j) : Price 0 (KC.I * g.psi τ j z) :=
    (Price.I.mul (b.price w.pay j)).mono (zero_add _).ge
  cases t with
  | det j =>
    rw [xi_det w.matches']
    exact ((Price.phase _).mul ((orient_price _).mul (r j))).mono (by simp)
  | emit i n =>
    rw [xi_emit w.matches']
    exact ((Price.phase _).mul (chorus_price fun j _ => r j)).mono (zero_add _).ge

include h

private theorem charge_price (w : Hit t a τ z) (ac : active f z) :
    Price (2 * f.c.dWidth) (charge v g t a τ z) :=
  (((Price.I.mul ((Price.mon _).ofK.pow 2)).mul (h.price ac a τ)).mul (xi_price b w)).mono (by simp)

private theorem money_price (w : Hit t a τ z) (ac : active f z) :
    Price 0 (money v g t z a τ) :=
  (((orient_price _).mul (h.price ac a τ)).mul (xi_price b w)).mono (by simp)

private theorem charge_nil (ac : active f z) (n : ¬ Hit t a τ z) :
    charge v g t a τ z = 0 := by
  unfold charge
  by_cases e : v.amount a τ z = 0
  · rw [e, mul_zero, zero_mul]
  have s := h.nil ac e
  by_cases m : t.Matches a τ
  · have c : ¬ Color f (booth t) z := fun d => n ⟨s,m,d⟩
    cases t with
    | det j =>
      rw [xi_det m, b.nil s (j := j) c]
      simp only [mul_zero]
    | emit i k =>
      rw [xi_emit m, chorus_zero (by omega), mul_zero, mul_zero]
      intro j hj
      rw [b.nil s, mul_zero]
      rw [singer hj]; exact c
  · rw [Ticket.xi.eq_def, ite_eq_right m, mul_zero]

section
omit b
variable {l : f.Leaf} [Geo.MeridianTheory]
include u

private abbrev threshold (f : Gateway) := 0.01 * priceKey f
private abbrev fee (t : Ticket f) := -f.c.ω + tax t

private theorem balance (c : Call t z) (p : Pawn f l z)
    {d r} (cost : 0.11 * f.c.ω ≤ d ∧ fee t < -d ∧ r ≤ threshold f)
    (speed : Drift.Speed f.c (baton f a l) (patch f z) d)
    (src : ∀ x ∈ patch f z, Price r (charge v g t a l.1 x)) :
    Drift.Balance f.c (baton f a l) (patch f z) d (fee t) r (threshold f)
      (symbol t a l) (charge v g t a l.1) (v.B a l) where
  speed := speed
  wins := cost.2.1
  low _ gx := low_symbol u (c.move u gx) (p.move u gx) a
  hol := h.hol c.act a l
  initial := ⟨_, fun _ gx => h.bound (active_move u c.act gx) a l⟩
  source := src
  allowance := cost.2.2
  equation x gx := by
    have cx := c.move u gx
    obtain ⟨y,Y,P⟩ := h.div cx.act cx.here (p.move u gx).here cx.live a
    refine ⟨y, Y.mono ?_, ?_⟩
    · rw [neg_mul]; exact neg_le_neg cost.1
    · rw [symbol, ← Drift.along_eq]; exact P

include b
variable [ArcTheory]

private theorem quiet (c : Call t z) (n : ¬ Hit t a l.1 z) :
    Price (40 * f.c.ω) (atom v a l z • dyad f l z) := by
  by_cases e : v.B a l z = 0
  · rw [atom, e, mul_zero, zero_smul]; exact Price.zero
  have p : Pawn f l z := ⟨c.act, (h.support c.act e).1⟩
  have quiet (x) (gx : x ∈ patch f z) :
      Price (threshold f) (charge v g t a l.1 x) := by
    rw [charge_nil b h (active_move u c.act gx) (fun m => n (m.move u (patch_back u gx)))]
    exact Price.zero
  have g := balance u h c p (by
    refine ⟨?_, ?_, le_rfl⟩ <;> xpay f.c.y.pos [tax_range t])
    (p.hurried u a) quiet
  exact (((unit_exact f).inv.price.mul (g.price z patch_self)).smul (dyad_price u p)).mono
    (by unfold threshold priceKey; xpay f.c.y.pos [tax_range t])

private abbrev margin (f : Gateway) := f.c.ω * 1e-8

private theorem leading (c : Call t z) (w : Hit t a τ z) (i) :
    Price (margin f)
      (atom v a (τ,i) z -
        (unit f)⁻¹ * (charge v g t a τ z / symbol t a (τ,i) z)) := by
  have gp := balance u h c (market_pawn u w.pay i)
    (by unfold threshold priceKey; xpay f.c.y.pos [tax_range t])
    (fast u w.pay a i)
    (fun _ gx => charge_price b h (w.move u gx) (active_move u c.act gx))
  rw [atom, ← mul_sub, ← neg_add_cancel_left (f.c.ω + 5 * f.c.dWidth) (margin f)]
  apply (unit_exact f).inv.price.mul
  exact gp.answer (by unfold threshold priceKey; xpay f.c.y.pos [tax_range t]) z patch_self

end

section
omit b h
omit [Request] [Design] [Forecast] in
private theorem identity (a : Bool) (w d k m x : KC) (hw : w ≠ 0) (hd : d ≠ 0) :
    orient a * m * x * ((d^3)⁻¹ * k⁻¹) =
      (w*d^5)⁻¹ * (KC.I * d^2 * m * x / (w⁻¹ * (KC.I * (orient a * k)))) := by
  cases a <;> simp [orient] <;> field_simp

private theorem remainder :
    chunk v z a τ - money v g t z a τ • offer t τ z =
      ∑ i, (atom v a (τ,i) z - (unit f)⁻¹ * (charge v g t a τ z / symbol t a (τ,i) z)) •
        dyad f (τ,i) z := by
  rw [chunk, offer_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul _ (divisor ..)⁻¹, smul_smul, ← sub_smul, symbol_eq, mon_neg, KC.ofK_inv,
    divisor_orient _ a, money, identity a _ _ _ _ _ (ExactPrice.mon _).ofK.low.ne_zero
      (ExactPrice.mon f.c.dWidth).ofK.low.ne_zero]
  rfl

end

section
variable [Geo.MeridianTheory] [ArcTheory]
include u

theorem chunk_quiet (c : Call t z) (n : ¬ Hit t a τ z) :
    Price (40 * f.c.ω) (chunk v z a τ) :=
  Price.sum fun _ _ => quiet u b h c n

theorem chunk_price (c : Call t z) (a τ) :
    Price (-23 * η) (chunk v z a τ) := by
  by_cases w : Hit t a τ z
  · have p := (money_price b h w c.act).smul (peek_price u (c.view u) w.pay)
    rw [← sub_add_cancel (chunk v z a τ) (money v g t z a τ • offer t τ z), remainder]
    exact (Price.sum fun i _ =>
      ((leading u b h c w i).smul (dyad_price u (market_pawn u w.pay i))).mono
        (by xpay f.c.y.pos [])).add (p.mono (by xpay f.c.y.pos [tax_range t]))
  · exact (chunk_quiet u b h c w).mono (by xpay f.c.y.pos [])

private theorem chunk_test (c : Call t z) (w : Hit t a τ z) {e : KM} (p : Plate f z e) :
    Price A (pair e (chunk v z a τ) - money v g t z a τ * pair e (offer t τ z)) := by
  rw [← pair_smul, ← pair_sub, remainder, pair_sum]
  simp only [pair_smul]
  exact Price.sum fun i _ =>
    ((leading u b h c w i).mul (p.gain w.pay i)).mono (by xpay f.c.y.pos [])

end

section
omit b
include u

omit h in
private theorem stands (z : Place) :
    ∃ s : Finset f.Txn, ∀ l : f.Leaf, portico f l z → l.1 ∈ s :=
  let k := (finite_portico u.won z).image Prod.fst
  ⟨k.toFinset, fun l p => k.mem_toFinset.mpr ⟨l, p, rfl⟩⟩

/-- Finite-sum stress expansion. -/
private theorem returns (c : Call t z) {s : Finset f.Txn}
    (all : ∀ l : f.Leaf, portico f l z → l.1 ∈ s) :
    Price (40 * f.c.ω) (total f z (S z) - ∑ τ ∈ s, ∑ a, chunk v z a τ) := by
  have ident : (∑ τ ∈ s, ∑ a, chunk v z a τ) = (unit f)⁻¹ • v.stress z := by
    rw [Finset.sum_comm, Bid.stress, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [finsum_eq_sum_of_support_subset (s := s ×ˢ Finset.univ)]
    · rw [Finset.sum_product]
      simp only [Finset.smul_sum, smul_smul, outer_eq, chunk, atom]
    · intro l nz
      have p : v.B a l z ≠ 0 := by
        intro e
        apply nz
        simp only [e, zero_smul]
      exact Finset.mem_product.mpr ⟨all _ (h.support c.act p).1, Finset.mem_univ _⟩
  have n := (volume_exact u c.act).mul (ExactPrice.mon (rate f.c)).ofK
  have i : (unit f)⁻¹ =
      (f.c.volume z * mon (rate f.c))⁻¹ * (f.c.volume z * (f.c.brass : KC)^3) := by
    rw [eq_inv_mul_iff_mul_eq₀ n.low.ne_zero, rate_bridge, ← mul_assoc (f.c.volume z),
      mul_inv_cancel_right₀ (unit_exact f).low.ne_zero]
  rw [total, ident, i, mul_smul, ← smul_sub]
  exact (n.inv.price.smul (h.return_law c.act c.here)).mono
    (by unfold priceKey; xpay f.c.y.pos [])

end

variable [Geo.MeridianTheory] [ArcTheory]
include u

theorem price (c : Call t z) : Price (-23 * η) (total f z (S z)) := by
  obtain ⟨s,m⟩ := stands u z
  rw [← sub_add_cancel (total f z (S z)) (∑ τ ∈ s, ∑ a, chunk v z a τ)]
  exact ((returns u h c m).mono (by xpay f.c.y.pos [])).add (Price.sum fun _ _ =>
    Price.sum fun _ _ => chunk_price u b h c _ _)

theorem silent (c : Call t z) (n : ∀ a τ, ¬ Hit t a τ z) :
    Price (40 * f.c.ω) (total f z (S z)) := by
  obtain ⟨s,m⟩ := stands u z
  rw [← sub_add_cancel (total f z (S z)) (∑ τ ∈ s, ∑ a, chunk v z a τ)]
  exact (returns u h c m).add (Price.sum fun _ _ => Price.sum fun _ _ =>
    chunk_quiet u b h c (n _ _))

/-- Readout against a price-controlled test, casting the result
as any convenient finite sum. `Y` is the predicted contribution by
transaction and sign. -/
theorem report {ι : Type} {e : KM}
    (c : Call t z) (p : Plate f z e)
    (Y : f.Txn → Bool → KC) (s : Finset ι) (τ : ι → f.Txn)
    (inj : Function.Injective τ)
    (cover : ∀ r a, Y r a ≠ 0 → ∃ i ∈ s, τ i = r)
    (off : ∀ r a, ¬ Hit t a r z → Y r a = 0)
    (hit : ∀ r a, Hit t a r z →
      Couple A (-100 * η) (money v g t z a r * pair e (offer t r z)) (Y r a)) :
    Couple A (-100 * η) (pair e (total f z (S z))) (∑ i ∈ s, ∑ a, Y (τ i) a) := by
  classical
  obtain ⟨k,m⟩ := stands u z
  let R := s.image τ ∪ k
  have read := Pole.price_pair p.price (returns u h c (s := R)
    (fun l a => Finset.mem_union_right _ (m l a)))
  simp only [pair_sub, pair_sum] at read
  have sum : (∑ i ∈ s, ∑ a, Y (τ i) a) = ∑ r ∈ R, ∑ a, Y r a := by
    refine Eq.trans (Finset.sum_image (f := fun r => ∑ a, Y r a) (g := τ) inj.injOn).symm
      (Finset.sum_subset Finset.subset_union_left (fun r _ nr => Finset.sum_eq_zero fun a _ =>
        by_contra fun nz => nr (Finset.mem_image.mpr (cover r a nz))))
  rw [sum]
  have incl (r a) : Couple A (-100 * η) (pair e (chunk v z a r)) (Y r a) := by
    by_cases w : Hit t a r z
    · exact Couple.trans (Couple.of_right (hit r a w).left
        ((chunk_test u b h c w p).mono (by xpay f.c.y.pos [])) (acuity_pos _).le) (hit r a w)
    · rw [off r a w]
      refine Couple.of_right Price.zero ?_ (acuity_pos _).le
      rw [sub_zero]
      exact (Pole.price_pair p.price (chunk_quiet u b h c w)).mono (by xpay f.c.y.pos [])
  have ok : Couple A (-100 * η) (∑ r ∈ R, ∑ a, pair e (chunk v z a r)) (∑ r ∈ R, ∑ a, Y r a) :=
    Couple.sum fun r _ => Couple.sum fun a _ => incl r a
  exact Couple.trans
    (Couple.of_right ok.left (read.mono (by xpay f.c.y.pos [])) (acuity_pos _).le) ok

end Pressure

/-! ## Common payment steps -/

variable (u : f.Usable) {t : Ticket f} {z : Place} {a : Bool} {τ : f.Txn}
include u

theorem spiral_phase (m : market f τ z) (a) :
    Couple A 0 (spiral f a τ z) (KC.phase (orient a * f.whistle τ z.2.1)) := by
  obtain ⟨k,d,p⟩ := (u.won.exchange m.1).small .regular
  have e := IntK.wave_eq_one d
  rw [KC.wave, mul_div_cancel₀ k (mul_ne_zero two_ne_zero K.pi_pos.ne')] at e
  have s : KC.phase (orient a * k) = 1 := by
    cases a <;> simp [orient, KC.phase_neg, e]
  refine ⟨Price.phase _, Price.phase _, ?_⟩
  rw [← mul_one (KC.phase _), ← s, ← KC.phase_add, ← mul_add]
  apply Price.phase_sub
  rw [← mul_sub, add_sub_add_left_eq_sub]
  exact ((orient_exact a).price.mul (p z.2 Road.cell_self)).mono (by xpay f.c.y.pos [])

theorem Hit.ac (w : Hit t a τ z) : active f z := w.color.act u

theorem Hit.booth (w : Hit t a τ z) : f.stop τ = booth t :=
  market_booth u w.pay w.color

theorem Hit.precise (w : Hit t a τ z) : f.Precise τ z.2.1 :=
  w.color.precise u (w.booth u)

theorem amount {v : Bid f} {g : Glass f} {launch : Launch f} {S : Place → KM}
    (h : v.Law g t launch S) (w : Hit t a τ z)
    {req : KC} (ask : Price (f.c.ω * 1e-10) (productAt launch a τ z - req)) :
    Couple A 0 (v.amount a τ z) (t0 f.toFoundry τ * req) := by
  apply Couple.symm (Couple.of_right (h.price (w.ac u) _ _) ?_ (acuity_pos _).le)
  apply Price.sub_symm
  refine ((h.leading (w.ac u) w.pay _ w.matches').mono (by xpay f.c.y.pos [])).sub_trans ?_
  rw [principal, ← mul_sub]
  exact ((exact_t0 u.won.seed τ).ofK.price.mul ask).mono (by xpay f.c.y.pos [])

end

/-!
## Detuning profile

Assembly of the primary test, combining both orientations.
-/

section
open ZoomCalc Spool Stress Glider EE

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

namespace Detune
open scoped ComplexConjugate
local notation "A" => acuity f.c
local notation "η" => f.c.η

section
variable (q : Book f) (j : f.Glider) (z : Place)

def plate := f.c.volume z • star (q.wave j z.2)

def envelope : K :=
  (recipes q).boost j * K.exp (-(recipes q).widthD j * (f.across j.1 z.2.1)^2)

variable (o : f.Detuner → K)

/-- One sign, before recombination. -/
def voice (d : f.Detuner) (a : Bool) : KC :=
  envelope q j z * (KC.phase (orient a * f.signal d z.2.1) / 2 *
    KC.ofK (f.bell (.inl d) z.2.2 * o d))

open Classical in
def readout : f.Txn → Bool → KC
  | .inl d, a => if j.1 = d.1 then voice q j z o d a else 0
  | .inr _, _ => 0

abbrev index (j : f.Glider) (i : Fin (2 * f.c.singers)) : f.Txn := Sum.inl (j.1, i)

omit [Request] [Design] [Forecast] in
private theorem halves (x : K) :
    ∑ a, KC.phase ((orient a : K) * x) / 2 = KC.ofK (K.cos x) := by
  rw [Fintype.sum_bool, ← add_div, div_eq_iff two_ne_zero]
  simp only [orient, ↓reduceIte, Int.cast_one, Bool.false_eq_true, Int.cast_neg, neg_mul, one_mul,
    mul_two]
  ext <;> simp

theorem cover (τ a) (nz : readout q j z o τ a ≠ 0) :
    ∃ i ∈ Finset.univ, index j i = τ := by
  cases τ with
  | inr => exact (nz rfl).elim
  | inl d =>
    rw [readout] at nz
    split at nz
    · exact ⟨d.2, Finset.mem_univ _, by unfold index; rw [‹j.1 = d.1›]⟩
    · exact (nz rfl).elim

theorem profile :
    KC.ofK ((recipes q).profileD j z.2.1 z.2.2 o) =
      mon (rate f.c) * (∑ i, ∑ a, readout q j z o (index j i) a) := by
  have v (i) :
      ∑ a, readout q j z o (index j i) a =
        envelope q j z * KC.ofK (K.cos (f.signal (j.1,i) z.2.1) *
          (f.bell (.inl (j.1,i)) z.2.2 * o (j.1,i))) := by
    simp only [readout, ↓reduceIte, voice]
    rw [← Finset.mul_sum, ← Finset.sum_mul, halves, ← KC.ofK_mul (K.cos _)]
  simp only [v]
  rw [Kit.profileD, ← Finset.mul_sum, mul_assoc (mon (rate f.c)), mul_assoc (mon (rate f.c)),
    KC.ofK_mul, KC.ofK_mul, KC.ofK_sum, envelope]

end

omit [Request] [Design] [Forecast] in
private theorem join (a : Bool) (T P W x y d s k b F G : KC)
    (e : T * s^2 * P = 1) :
    orient a * (T * (P*b)) * (k * (orient a * (d * (s*x) * y))) *
      (W * (s * (G*F))) =
      2*W*d*(x*F)*(y*G) * (k/2 * b) := by
  have h : (orient a : KC) * orient a = 1 := by cases a <;> simp [orient]
  conv_rhs =>
    rw [← one_mul (_ * (_ * b)), ← one_mul (1 : KC)]
    congr
    rw [show (1:KC)*1 = (T*s^2*P) * ((orient a : KC)*orient a) by rw [e,h]]
  ring

variable {j : f.Glider} {z : Place} {o : f.Detuner → K} {q : Book f}
    {g : Glass f} {launch : Launch f} {v : Bid f} {S : Place → KM}

variable (u : f.Usable) (r : q.Pilot)
  (b : Clear q g) (h : v.Law g (.det j) launch S)
  (ask : (recipes q).AskD launch j z o)
include u

theorem tested (q : Book f) (j) (c : active f z) (s : KM) :
    testedD q j z s = mon (rate f.c) * pair (plate q j z) (total f z s) := by
  rw [plate, smul_pair, ← mul_assoc, mul_comm _ (f.c.volume z), ← pair_smul, total_eq u c]
  rfl

theorem loc {τ a} (w : Hit (.det j) a τ z) : stripeD f j z := by
  rcases τ with ⟨s,i⟩|d
  · have e : s = j.1 := w.booth u
    subst s
    exact ⟨w.color, i, (u.won.exchange w.pay.1).seat⟩
  · exact (show False from w.matches').elim

variable [Geo.MeridianTheory]
include r

theorem off (τ a) (n : ¬ Hit (.det j) a τ z) : readout q j z o τ a = 0 := by
  rcases τ with d | d
  · rw [readout]
    split
    · rename_i e
      rw [voice]
      by_cases b : f.bell (.inl d) z.2.2 = 0
      · rw [b, zero_mul, KC.ofK_zero, mul_zero, mul_zero]
      rw [envelope]
      have g := (recipes_good u r).det j
      have v : K.exp (-(recipes q).widthD j * (f.across j.1 z.2.1)^2) = 0 := by
        by_contra k
        have c : Color f j.1 z := gauss_support_real g.1.le g.2.exactPrice.low k
        exact n ⟨⟨c.cross u e.symm b, fun _ ne => (ne rfl).elim⟩, trivial, c⟩
      rw [v, mul_zero, KC.ofK_zero, zero_mul]
    · rfl
  · rfl

theorem plate_ok (ac : active f z) : Plate f z (plate q j z) := by
  have p := (volume_exact u ac).price.smul (price_star (wave_price u.geometry r j z.2))
  exact ⟨p.mono (by xpay f.c.y.pos []), fun m i =>
    (Pole.price_pair p (dyad_price u (market_pawn u m i))).mono (by xpay f.c.y.pos [])⟩

omit [Geo.MeridianTheory] in
private theorem factor (d a) :
    voice q j z o d a =
      let τ := Sum.inl d
      let W := f.c.volume (point f j.1 f.hole)
      let s := streak q j f.hole z.2.1
      (orient a : KC) *
        (t0 f.toFoundry τ * (recipes q).requestD d z.2.2 (o d)) *
        (KC.phase (orient a * f.whistle τ z.2.1) * (orient a * (spark q τ f.hole j * s))) *
        (W * conj ((third f τ : KC) * (s * flash q j f.hole))) := by
  have g : KC.ofK (K.exp (-(recipes q).widthD j * (f.across j.1 z.2.1)^2)) =
      streak q j f.hole z.2.1 * conj (streak q j f.hole z.2.1) :=
    (gauss_square (dye_pos u.geometry r ..).le _).symm
  dsimp only
  rw [voice, envelope, Kit.requestD, KC.ofK_mul, g, KC.ofK_mul ((recipes q).pot d), spark,
    map_mul, KC.conj_ofK, map_mul, join, KC.mul_conj (flash ..)]
  · have light : ((recipes q).boost j : KC) =
        2*f.c.volume (point f j.1 f.hole)*dropFee f * (flash q j f.hole).normSq := by
      simp only [recipes, Polar.light, KC.ofK_mul, real_volume, KC.ofK_ofNat]
    rw [light]
    rfl
  · rw [← KC.ofK_pow, ← KC.ofK_mul, ← KC.ofK_mul]
    dsimp only [recipes]
    rw [mul_inv_cancel₀, KC.ofK_one]
    exact mul_ne_zero (exact_t0 u.won.seed _).low.ne_zero
      (pow_ne_zero _ (Moment.third_cost u.won _).low.ne_zero)

theorem nil (ns : ¬ stripeD f j z) : (recipes q).profileD j z.2.1 z.2.2 o = 0 := by
  have t : KC.ofK ((recipes q).profileD j z.2.1 z.2.2 o) = 0 := by
    rw [profile]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ =>
      off u r _ _ (fun w => ns (loc u w)))
  simpa using congrArg KC.re t

variable [ArcTheory]
include b h ask

theorem hit (τ a) (w : Hit (.det j) a τ z) :
    Couple A (-100 * η)
      (money v g (.det j) z a τ * pair (plate q j z) (offer (.det j) τ z))
      (readout q j z o τ a) := by
  rcases τ with d | d
  swap
  · exact (show False from w.matches').elim
  have e : j.1 = d.1 := (w.booth u).symm
  have k : Near f z (point f j.1 f.hole) := by
    rw [e]
    exact near_meet u w.pay ((u.won.banners.cluster d).mono (by xpay f.c.y.pos []))
  have t := amount u h w (ask.request _ _ e (w.ac u) w.color (w.precise u) w.pay)
  have s := Couple.refl («η» := A) (orient_price a)
  have x := (spiral_phase u w.pay a).mul (s.mul (b.tw w.pay w.color k))
  rw [readout, ite_eq_left e, money, xi_det w.matches', plate, smul_pair, star_offer, factor u r]
  exact (((s.mul t).mul x).mul
    ((k.volume u).mul (peek_det u r w.pay w.color k).conj)).mono (by xpay f.c.y.pos [])

theorem result : (recipes q).ReturnD q j z o (S z) := by
  by_cases d : Color f j.1 z
  · have c : Call (.det j) z := call_det u d
    have p : Plate f z (plate q j z) := plate_ok u r c.act
    refine ⟨?_, ?_, nil u r⟩
    · have inj : Function.Injective (index j) :=
        fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2
      have k := Pressure.report u b h c p _ _ _ inj (cover q j z o)
        (off u r) (hit u r b h ask)
      rw [tested u _ _ c.act, profile, ← mul_sub]
      exact ((Price.mon _).ofK.mul k.err).mono (by xpay f.c.y.pos [])
    · intro n
      have k := Pressure.silent u b h c (fun _ _ w => n (loc u w))
      rw [tested u _ _ c.act]
      exact ((Price.mon _).ofK.mul (Pole.price_pair p.price k)).mono (by xpay f.c.y.pos [])
  · have n : ¬ stripeD f j z := fun g => d g.1
    have e : testedD q j z (S z) = 0 := by
      unfold testedD
      rw [wave_nil r d, star_zero]
      exact zero_pair _
    refine ⟨?_, fun _ => e.symm ▸ Price.zero, nil u r⟩
    rw [e, nil u r n, KC.ofK_zero, sub_zero]
    exact Price.zero

end Detune
end

/-!
## Emission profile

Assembly of the two polarizations, combining both twins.
-/

section
open ZoomCalc Spool Stress Glider EE

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

namespace Emit
local notation "A" => acuity f.c
local notation "η" => f.c.η

section
variable (q : Book f) (z : Place)

def fog (c : f.Cell) :=
  gauss ((recipes q).widthE c) (f.across (f.portAt c).1 z.2.1)

def bar (c : f.Cell) :=
  (f.bell (.inr (c,true)) z.2.2 : KC) * fog q z c

/-- Emission of one twin. -/
def voice (o : f.Cell → PairC) (d : f.Emit) (i : Fin 2) :=
  bar q z d.1 * ((music q).column d i * ((recipes q).ink d ⬝ᵥ o d.1))

open Classical in
def readout (j : f.Target) (n : Fin f.c.banner) (o : f.Cell → PairC) (i : Fin 2) :
    f.Txn → Bool → KC
  | .inr d, true => if f.aim d.1 = (j,n) then voice q z o d i else 0
  | _, _ => 0

end

variable (u : f.Usable) {q : Book f} (r : q.Pilot)
  {g : Glass f} {j : f.Target} {n : Fin f.c.banner} {z : Place}
  {s : Finset f.Cell} {o : f.Cell → PairC} {launch : Launch f}

local notation "ticket" => Ticket.emit j n
local notation "Y" => readout q z j n o

include u

theorem bell (d : f.Emit) : f.bell (.inr d) = f.bell (.inr (d.1,true)) := by
  rcases d with ⟨_, _ | _⟩
  · exact (u.won.banners.twin _).symm
  · rfl

omit u in
theorem aimed {c} (m : f.aim c = (j,n)) :
    f.portAt c = f.port j ∧ f.carrierAt c = f.carrier j ∧
      f.times c = n.val + 1 ∧ voucher f c = ticket := by
  simp [Press.portAt, Press.carrierAt, Press.times, Press.target, voucher, m]

include r

variable (ask : (recipes q).AskE launch j n z o s)

include ask in
theorem active (i τ a) (nz : Y i τ a ≠ 0) :
    Hit ticket a τ z ∧ ∃ d ∈ s ×ˢ Finset.univ, Sum.inr d = τ := by
  rcases τ with _ | d
  · cases a <;> exact (nz rfl).elim
  cases a
  · exact (nz rfl).elim
  rw [readout] at nz
  split at nz
  swap
  · exact (nz rfl).elim
  rename_i m
  rw [voice, bar, ne_eq, mul_eq_zero, mul_eq_zero] at nz
  obtain ⟨b,g⟩ := not_or.mp (not_or.mp nz).1
  have b0 : f.bell (.inr (d.1,true)) z.2.2 ≠ 0 := fun h => b (by rw [h, KC.ofK_zero])
  have gold := emit_gold u r d.1
  have c : Color f (f.portAt d.1).1 z :=
    gauss_support gold.pos.le gold.bright.exactPrice.low g
  refine ⟨⟨⟨c.cross u rfl (by rw [bell u d]; exact b0), ?_⟩, ⟨rfl,m⟩,
      (by rw [booth, ← (aimed m).1]; exact c)⟩, d, Finset.mem_product.mpr
      ⟨(ask.cells _).mpr ⟨m,b0⟩, Finset.mem_univ _⟩, rfl⟩
  intro k h
  have e : k = f.carrierAt d.1 := by_contra fun ne => h (Finsupp.single_eq_of_ne ne)
  rw [e, (aimed m).2.1]
  exact ask.inner.outer

theorem choir (c : f.Cell) (x : f.Glider → KC) :
    chorus f (f.portAt c) (f.times c) (fun j => x j * streak q j (stool f c) z.2.1) =
      chorus f (f.portAt c) (f.times c) x * fog q z c := by
  simp only [chorus, fog, recipes, curtain]
  rw [gauss_sum (fun j _ => ((dye_gold u.geometry r j (stool f c)).pos_nsmul
    (f.times_pos c)).pos.le), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [gauss_nsmul (dye_pos u.geometry r ..).le, mul_pow, mul_div_right_comm, streak, singer hj]

def performance (q : Book f) (d : f.Emit) :=
  chorus f (f.portAt d.1) (f.times d.1) (spark q (.inr d) (stool f d.1))

variable (b : Clear q g)

include b in
theorem song {d} (w : Hit ticket true (.inr d) z) :
    Couple A 0 ((ticket).xi g.psi true (.inr d) z)
      (performance q d * fog q z d.1) := by
  have m : f.aim d.1 = (j,n) := w.matches'.2
  have s := spiral_phase u w.pay true
  rw [Press.whistle, Pi.zero_apply, mul_zero, KC.phase_zero] at s
  rw [xi_emit w.matches', ← (aimed m).2.2.1, ← (aimed m).1, performance, ← choir u r]
  rw [← one_mul (chorus f _ _ (fun k => spark q _ _ k * _))]
  refine (s.mul (chorus_couple (fun k hk => b.tw w.pay ?_ ?_))).mono (zero_add _).ge
  · rw [singer hk, (aimed m).1]
    exact w.color
  · rw [singer hk]
    exact near_center u w.pay

omit r in
private theorem factor (d : f.Emit) (i) :
    voice q z o d i =
      t0 f.toFoundry (.inr d) * (recipes q).requestE d z.2.2 (o d.1) *
      (performance q d * fog q z d.1) *
      (third f (.inr d) * (sound f d.1 i * (if i = 0 then (ratio f (.inr d) : KC) else 1))) := by
  have e : (music q).column d i =
      (t0 f.toFoundry (.inr d) * performance q d * (third f (.inr d) : KC)) *
      (sound f d.1 i * (if i = 0 then (ratio f (.inr d) : KC) else 1)) := rfl
  rw [voice, e, bar, Kit.requestE, bell u d]
  ring

variable [Geo.MeridianTheory]

theorem duo (c : f.Cell) (i) :
    (∑ b, voice q z o (c,b) i) =
      mon (inkFee f.c) * (bar q z c * o c i) := by
  rw [Fintype.sum_bool, voice, voice, ← mul_add]
  rw [show (recipes q).ink = (music q).row (mon (inkFee f.c)) from rfl,
    Stereo.stereo _ u.won (music_ready u r), mul_left_comm]

include ask
omit u r [Geo.MeridianTheory] in
theorem call : Call ticket z :=
  call_emit j n ask.act ask.here ask.inner

local notation "scale'" i => KC.ofK (mon (rate f.c + f.c.ω + hue f.c i))

theorem profile (i) :
    (recipes q).profileE j z.2.1 z.2.2 o s i =
      (scale' i) * (∑ d ∈ s ×ˢ Finset.univ, ∑ a, Y i (.inr d) a) := by
  rw [Kit.profileE, mon_add, KC.ofK_mul, mul_assoc, Finset.sum_product]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have m := ((ask.cells c).mp hc).1
  have h (d) : ∑ a, Y i (.inr (c,d)) a = voice q z o (c,d) i := by
    rw [Fintype.sum_bool, readout, readout, ite_eq_left m, add_zero]
    simp
  simp only [h]
  rw [duo u r, ← (aimed m).1]
  rfl

theorem nil (nc : ¬ Color f (booth ticket) z) :
    (recipes q).profileE j z.2.1 z.2.2 o s = 0 := by
  funext i
  rw [profile u r ask]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    by_contra fun g => nc (active u r ask _ _ _ g).1.color)

omit r in
theorem plate (i) : Plate f z (hear ticket z i) := by
  have v := (call ask).view u
  refine ⟨(v.hear_price u i).mono ?_, fun m k => v.hear_dyad u m i k⟩
  rw [hue]
  split <;> xpay f.c.y.pos []

omit u r ask [Geo.MeridianTheory] in
theorem tested (s' : KM) (i) :
    testedE f (ticket).label z s' i =
      (scale' i) * pair (hear ticket z i) (total f z s') := by
  rw [testedE, ear_eq, add_assoc, mon_add (rate f.c), KC.ofK_mul, mul_comm (mon (rate f.c) : KC),
    mul_assoc, ← pair_smul _ (total f z s')]
  rw [total, smul_smul, mul_inv_rev, ← mul_assoc (mon (rate f.c) : KC),
    mul_inv_cancel₀ (ExactPrice.mon _).ofK.low.ne_zero, one_mul]

omit r in
theorem weak_price (s' : KM)
    (p : Price (-100 * η) (pair (hear ticket z 0) (total f z s'))) :
    Price (rate f.c + f.c.dWidth - f.c.ω * 1e-6) (weakE f (ticket).label z s') := by
  rw [hear, smul_pair, hue, ite_eq_left rfl] at p
  have d := (ExactPrice.mon f.c.dWidth).ofK
  have low := ((call ask).view u).quarter_low u
  have k := low.div d.price d.low.ne_zero
  have w := p.div k
  rw [mul_div_cancel_left₀ _ k.ne_zero] at w
  rw [weakE, ← total_eq u ask.act s', pair_smul]
  exact (((volume_exact u ask.act).mul (ExactPrice.mon _).ofK).price.mul w).mono
    (by xpay f.c.y.pos [])

variable [ArcTheory] {v : Bid f} {S : Place → KM}
    (h : v.Law g (.emit j n) launch S)
include b h

theorem hit (i τ a) (w : Hit ticket a τ z) :
    Couple A (-100 * η) (money v g ticket z a τ * pair (hear ticket z i) (offer ticket τ z))
      (Y i τ a) := by
  rcases τ with _|d
  · exact (show False from w.matches').elim
  have ⟨e,m⟩ : a = true ∧ f.aim d.1 = (j,n) := w.matches'
  subst a
  have c := (call ask).view u
  have c' := center_view u d.1
  rw [(aimed m).2.2.2] at c'
  have k := c.peek_emit u w.pay c' (near_center u w.pay) i
  have t := amount u h w (ask.request d m w.color (w.precise u) w.pay)
  rw [money, show orient true = 1 from rfl, Int.cast_one, one_mul,
    readout, ite_eq_left m, factor u, sound, (aimed m).2.2.2]
  exact ((t.mul (song u r b w)).mul k).mono (by xpay f.c.y.pos [])

theorem result : (recipes q).ReturnE j n z o s (S z) := by
  have c := call ask
  have test (i) := Pressure.report u b h c (plate u ask i) (Y i) _ Sum.inr
    Sum.inr_injective
    (fun τ a nz => (active u r ask i τ a nz).2)
    (fun τ a n => by_contra fun nz => n (active u r ask i τ a nz).1)
    (hit u r ask b h i)
  have quiet (nc : ¬ Color f (booth ticket) z) :=
    Pressure.silent u b h c (fun _ _ w => nc w.color)
  have unit := (volume_exact u ask.act).mul (ExactPrice.mon (rate f.c)).ofK
  refine ⟨?_, weak_price u ask _ (test 0).left, ?_, ?_, ?_, nil u r ask⟩
  · rw [← total_eq u ask.act (S z)]
    exact (unit.price.smul (Pressure.price u b h c)).mono (by xpay f.c.y.pos [])
  · intro i
    rw [tested, profile u r ask, ← mul_sub]
    exact ((Price.mon _).ofK.mul (test i).err).mono (by rw [hue]; split <;> xpay f.c.y.pos [])
  · intro nc
    rw [← total_eq u ask.act (S z)]
    exact (unit.price.smul (quiet nc)).mono (by xpay f.c.y.pos [])
  · intro nc i
    rw [tested]
    exact ((Price.mon _).ofK.mul (Pole.price_pair (plate u ask i).price (quiet nc))).mono
      (by rw [hue]; split <;> xpay f.c.y.pos [])

end Emit
end

/-! ## Assembly -/

open ZoomCalc

theorem polarization
    [Request] [Design] [Forecast] [Zoom]
    [Geo.MeridianTheory] [ArcTheory] [TransferTheory] [FilterTheory] :
    Theory where
  kit {f} {q} u r := by
    refine ⟨recipes q, recipes_good u r, ?_⟩
    intro n a y pos pin
    obtain ⟨g,s,b⟩ := shielded u r pos pin
    exact ⟨g, s, fun h ask => Detune.result u r b h ask,
      fun h ask => Emit.result u r ask b h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Polar.polarization

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar
