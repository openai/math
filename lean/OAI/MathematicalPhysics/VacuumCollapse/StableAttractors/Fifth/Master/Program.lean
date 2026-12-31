module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Station
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Programming the saturation trees

Master.2. Above the synchronized output (height 0), use saturation
trees to height N+1, including the three modes at the root to kill
variations. These are the trees for a single delivered output (one
feedback port or final pump). Here we schedule them, calculate the
cancellation, and compile **locally**, one node at a time. In
`Forest` we compile globally (including synchronized front end).

Highlights:

* Tree prescription `Kind`, `arity`, `child`.
* Exact timing and pricing: `rate` and `lag` at any height;
  `sync_legal`, `legal`, `fine`.
* Saturation algebra (killing variations): `score_step`.
* Local compiler: `Mill.exists_good` from the density rank-one
  synthesis theorem. This meets any job for height h+1, producing
  one gate and a number of jobs for height h.
* Compiler invariants: `OK` (the job), `Shipped` (regularity of
  output, delivery from cuts, guard-related `Trace`), `Hit`
  (base value and variation). They all compose: `Node.Works`.

Height convention: `arity h k` is for the gate producing kind `k`
output at height h+1. Child height h.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Program

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open Gauge Studio
open Ep (K)
variable [Epoch]
open Ep (b a s Δ delay)
open Ep.delay (quantum)

/-- Choose large enough for `3^N` price amplification. -/
def N : ℕ := Epoch.num 17000000 ^ 3

def maxPrice : ℝ := Epoch.big 17000000 * s

section
variable [Ladder]

theorem many : 1000 ≤ N := by unfold N; price
theorem N_ne : N ≠ 0 := by have := many; omega

theorem surcharge : maxPrice / 3 ^ N ≤ b / 10 := by
  have n : (N : ℝ) ≤ 3 ^ N := by exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 3) (n := N)).le
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left n (show 0 ≤ b/10 by price only))
  unfold N maxPrice
  price only

end

/-! ## Timing

Use an integral number of epoch steps with exact calibrated
base price as the synchronize rate. Its delay is close to
2(b+1)−1+a; the rate `A` is in [b,b+1].

For each saturation layer a continuous schedule is rounded
at endpoints; the schedule includes dimming to use the fine
quadrature (`FineGain`). Use upper rounding; `quantum` in K-exponent units.
-/

section
variable [Cur]

def tick (t : ℝ) : ℤ := ⌈t * Real.log K.val / Δ⌉

def beat : ℤ := tick (2*(b+1)-1+a - quantum)
def A : ℝ := (delay beat+1-a)/2
def D : ℝ := A / (N-1)

def dimmer : ℝ := Real.log (Ep.slow 1) / Real.log K.val

omit [Epoch] in
theorem logK : 0 < Real.log K.val := Real.log_pos K.one_lt

/-- Sufficient goodness of epoch for all scheduling bounds. -/
structure Current : Prop where
  step : quantum ≤ 1
  dim : 0 ≤ dimmer ∧ dimmer ≤ 1
  slow : 0 < (Ep.slow 1 : ℝ)

end

theorem current : Ev Current := by
  have h : Ev (quantum ≤ 1) := Ep.delay.cv.eventually (ge_mem_nhds one_pos)
  evt [h, slow_large 1 1, slow_small 1 1 one_pos] with h l u
  simp only [RCLike.norm_natCast, Real.rpow_one] at u
  have p := one_pos.trans l
  exact ⟨h,
    ⟨(div_pos (Real.log_pos l) logK).le, (div_le_one logK).mpr (Real.log_le_log p u)⟩, p⟩

section
variable [Cur]

theorem beat_delay : delay beat = 2*A - 1 + a := by unfold A; ring

namespace Current

theorem rate (hc : Current) : b ≤ A ∧ A ≤ b+1 := by
  unfold A beat tick
  price +defeq only [hc.step, Ep.delay.rounded (2*(b+1)-1+a - quantum)]

variable [Ladder]

theorem beat_bounds (hc : Current) : 1.99*b ≤ delay beat ∧ delay beat ≤ 2.01*b := by
  price only [beat_delay, hc.rate]

theorem D_eq : D * (N-1) = A := div_mul_cancel₀ _ (by unfold N; price)

theorem margin (hc : Current) : 0 ≤ D ∧ D ≤ b/100 := by
  unfold D
  have hn : (0 : ℝ) < N-1 := by unfold N; price only
  refine ⟨div_nonneg (by price only [hc.rate]) hn.le, (div_le_iff₀ hn).mpr ?_⟩
  unfold N
  price only [hc.rate]

end Current
end

def date [Cur] : ℕ → ℤ
  | 0 => 0
  | j+1 => date j + beat

/-- Sync schedule (price A; one beat per layer, to land at `date 3`). -/
def sync [Cur] (j : ℕ) : Metro := ⟨A, date j, date (j+1)⟩

theorem sync_legal [Ladder] (j : ℕ) : Tariff.Legal (sync j).fee := by
  refine ⟨?_, ?_⟩
  · evt [current] with h
    let f := (sync j).fee
    change f.Fair
    have shift : f.shift = beat := add_sub_cancel_left _ _
    have sum : (∑ i, f.input i) = 3*A := by simp [f, sync, Metro.fee]
    refine ⟨h.rate.1, h.rate.2.trans (by price only), ?_, ?_, ?_, ?_⟩
    · rw [shift]; price only [h.beat_bounds]
    · intro i
      change A / 3 + _ ≤ A
      price only [h.rate]
    · rw [sum, shift, beat_delay]
      change A + _ ≤ _
      price only
    · rw [sum, shift, beat_delay]
      change 1 = K.val ^ (1-a + A + _ - _)
      ring_nf
      rw [Real.rpow_zero]
  · exact K.const_mag one_ne_zero

/-! ### Saturation tree

`h` is height above the synchronized output (leaves height 0).
Root height N+1. Nodes of types O, Q, H (irrelevant at the
root and leaves). At level 1 cubic O,H and quartic Q. Higher
up all cubic:

* Q chains on Q in first (+) position, other children O.
* H and O use three H children.
* root uses the three modes OOO, QOO, OOQ, combining
  to kill first variations.

Prices at levels 1..N (plus a geometrically growing surcharge):
O the rate A, Q has extra (N-h)D, H has extra D/2.
All siblings have exactly the same receipt lag. Crucially Q and O
even cost the same at level N.
-/

set_option backward.isDefEq.respectTransparency.types false in
/-- O (ordinary), Q (quartic lineage), H (helper for equal delays). -/
inductive Kind | o | q | helper
  deriving DecidableEq, Fintype

/-- Collision arity at height h+1. -/
def arity (h : ℕ) (k : Kind) : ℕ := if h = 0 ∧ k = .q then 4 else 3

/-- Kind of a child at given mode (`m`) and leg (`i`). -/
def child (h : ℕ) (k : Kind) (m : Mode) (i : ℕ) : Kind :=
  if h = N then
    if (m = 1 ∧ i = 0) ∨ (m = 2 ∧ i = 2) then .q else .o
  else if k = .q then
    if i = 0 then .q else .o
  else .helper

section
variable [Cur]

/-- Price correction for equal delays (before tip). -/
def extra (h : ℕ) (k : Kind) : ℝ :=
  if h = 0 ∨ h = N+1 then 0 else
    match k with
    | .o => 0
    | .q => ((N : ℝ)-h)*D
    | .helper => D/2

/-- Time overhead matching the extra price. -/
def overhead (h : ℕ) (k : Kind) : ℝ :=
  if h = 0 then 0
  else if h = N+1 then ((N : ℝ)-1)*D
  else ((h : ℝ)-1)*D - (if k = .helper then D/2 else 0)

/-- Root surcharge is 3^N x. -/
def tip (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | h+1 => 3^h * x

/-- First-step delay shortening to start tipping (pump output only). -/
def trim (x : ℝ) (h : ℕ) : ℝ := if h = 0 then 0 else x

/-- Node output price. -/
def rate (x : ℝ) (h : ℕ) (k : Kind) : ℝ := A + tip x h + extra h k

/-- Ideal time of receipt (in exponents) before rounding. -/
def eta (x : ℝ) (h : ℕ) (k : Kind) : ℝ :=
  delay (date 3) + h * (delay beat - dimmer) - trim x h + overhead h k

/-- Net lag (integral epochs), measured from cut sockets. -/
def lag (x : ℝ) (h : ℕ) (k : Kind) : ℤ :=
  if h = 0 then date 3 else tick (eta x h k)

theorem lag_round (x : ℝ) (h : ℕ) (k : Kind) :
    eta x h k ≤ delay (lag x h k) ∧ delay (lag x h k) < eta x h k + quantum := by
  by_cases hh : h = 0
  · subst h
    simp [eta, lag, trim, overhead, Ep.delay.pos]
  rw [lag, ite_eq_right hh]
  exact Ep.delay.rounded _

theorem child_extra (h : ℕ) (k : Kind) (m : Mode) (i : ℕ) :
    extra h (child h k m i) = extra h (child h k 0 i) := by
  by_cases e : h = N
  · subst h
    unfold child; rw [ite_eq_left rfl, ite_eq_left rfl]
    split_ifs <;> simp [extra]
  · simp [child, e]

omit [Cur] in
theorem child_helper (h : ℕ) (k : Kind) (m : Mode) (i : ℕ) :
    child h k m i = .helper ↔ h ≠ N ∧ k ≠ .q := by
  unfold child; split_ifs <;> simp_all

theorem child_lag (x : ℝ) (h : ℕ) (k : Kind) (m : Mode) (i : ℕ) :
    lag x h (child h k m i) = lag x h (child h k 0 0) := by
  simp only [lag, eta, overhead, child_helper]

theorem rate_zero (x : ℝ) (k : Kind) : rate x 0 k = A := by
  simp [rate, tip, extra]

variable [Ladder]

theorem extra_bounds (hc : Current) {h : ℕ} (hh : h ≤ N+1) (k : Kind) :
    0 ≤ extra h k ∧ extra h k ≤ A := by
  unfold extra
  split
  · price only [hc.rate]
  next nh =>
    have l : 1 ≤ h := by omega
    have u : h ≤ N := by omega
    cases k with
    | q => dsimp only; price only [l, u, hc.margin, Current.D_eq]
    | _ => dsimp only; price only [hc.rate, hc.margin]

/-- Equal delay device: along Q path pay back the quartic surplus,
via an extra D of delay per step in levels 2..N. The O siblings
keep up, but aren't allowed extra price themselves, so instead
use H children which *do* charge extra (D/2) and run a bit earlier.
This also ensures O keeps up as input to root. -/
theorem extra_balance {h n : ℕ} {k : Kind} (hh : h ≤ N) (hn : arity h k = n) :
    extra (h+1) k + (overhead (h+1) k - overhead h (child h k 0 0)) =
      (∑ i : Fin n, extra h (child h k 0 i)) + ((n : ℝ)-3)*A := by
  subst n
  by_cases hz : h = 0
  · subst h
    cases k <;> simp [extra, overhead, arity, N_ne]
    all_goals price only [Current.D_eq]
  by_cases he : h = N
  · subst h
    simp [child, extra, overhead, N_ne, arity]
  have h' : h ≠ N+1 := by omega
  rw [show arity h k = 3 by simp [arity, hz]]
  cases k <;>
    simp [hz, Fin.sum_univ_three, child, extra, overhead, h', he] <;> ring

theorem overhead_bounds (hc : Current) (h : ℕ) (k : Kind) :
    ((h : ℝ) - 2)*D ≤ overhead h k ∧ overhead h k ≤ h*D := by
  unfold overhead
  split_ifs <;> subst_vars <;> price only [hc.margin]

end

def AllowedTip (x : ℝ) := 0 ≤ x ∧ x ≤ maxPrice / 3^N

omit [Epoch] in
theorem trim_diff {x : ℝ} (hx : 0 ≤ x) (h : ℕ) :
    0 ≤ trim x (h+1) - trim x h ∧ trim x (h+1) - trim x h ≤ x := by
  cases h <;> simp [trim, hx]

omit [Epoch] in
theorem tip_step (x : ℝ) (h : ℕ) :
    tip x (h+1) = 3 * tip x h + (trim x (h+1) - trim x h) := by
  cases h <;> simp [tip, trim, pow_succ]
  ring

theorem tip_bounds {x : ℝ} (hx : AllowedTip x) {h : ℕ} (hh : h ≤ N+1) :
    0 ≤ tip x h ∧ tip x h ≤ maxPrice := by
  have ht : 3^N * x ≤ maxPrice := (le_div_iff₀' (by positivity)).mp hx.2
  cases h
  · exact ⟨le_rfl, (mul_nonneg (by positivity) hx.1).trans ht⟩
  · exact ⟨mul_nonneg (by positivity) hx.1, (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) hx.1).trans ht⟩

section
variable [Cur] [Ladder]

theorem rate_bounds (hc : Current) {x : ℝ} (hx : AllowedTip x) {h : ℕ} (hh : h ≤ N+1)
    (k : Kind) : b ≤ rate x h k ∧ rate x h k ≤ s ^ 2 := by
  unfold rate
  have t := tip_bounds hx hh
  unfold maxPrice at t
  price only [t, extra_bounds hc hh k, hc.rate]

variable {x : ℝ} {h : ℕ}

theorem parent_price (hc : Current) (hx : AllowedTip x) (hh : h ≤ N) (k j : Kind) :
    rate x (h+1) k / 3 + b / 10 ≤ rate x h j := by
  have l := extra_bounds hc (h := h) (by omega) j
  have u := extra_bounds hc (h := h+1) (by omega) k
  unfold rate
  price only [l, u, tip_step x h, trim_diff hx.1 h, hx.2.trans surcharge, hc.rate]

theorem duration (hc : Current) (hx : AllowedTip x) (h : ℕ) (k j : Kind) :
    1 ≤ delay (lag x (h+1) k - lag x h j) ∧ delay (lag x (h+1) k - lag x h j) ≤ 2.05*b := by
  rw [Ep.delay.sub]
  have hl := lag_round x h j
  have hu := lag_round x (h+1) k
  unfold eta at hl hu
  price only [hl, hu, hc.beat_bounds, trim_diff hx.1 h, hx.2.trans surcharge, hc.step, hc.dim,
    overhead_bounds hc h j, overhead_bounds hc (h+1) k, hc.margin]

theorem lag_nonneg (hc : Current) (hx : AllowedTip x) (h : ℕ) (k : Kind) :
    0 ≤ lag x h k := by
  have pos (i : ℤ) (hp : 0 < delay i) : 0 ≤ i :=
    Ep.delay.strictMono.le_iff_le.mp (Ep.delay.zero.trans_le hp.le)
  induction h with
  | zero =>
    have hb := pos beat (by price only [hc.beat_bounds])
    simp only [lag, ite_true, date]; omega
  | succ h ih =>
    have hp := pos _ (one_pos.trans_le (duration hc hx h k k).1)
    omega

/-- Row pricing identity at unrounded times. -/
theorem balance (x : ℝ) {n : ℕ} {k : Kind} (hh : h ≤ N) (hn : arity h k = n) :
    1-a + rate x (h+1) k + eta x (h+1) k - eta x h (child h k 0 0) + dimmer =
      ∑ i : Fin n, rate x h (child h k 0 i) := by
  have tipN : n * tip x h = 3 * tip x h := by
    subst n
    by_cases z : h = 0
    · simp [z, tip]
    · simp [arity, z]
  simp only [rate, eta, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  price only [tipN, beat_delay, extra_balance hh hn, tip_step x h]

end

/-! ### Saturation tariff

All modes use a common tariff (one sum gate); for `n` we will use
the arity. The actual gain includes a rounding factor.
-/

section
variable [Cur] (n : ℕ) (x : ℝ) (h : ℕ) (k : Kind)

/-- Exact exponent for gain. -/
def exponent :=
  1-a + rate x (h+1) k + delay (lag x (h+1) k - lag x h (child h k 0 0)) -
    ∑ i : Fin n, rate x h (child h k 0 i)

def fee : Tariff n where
  before := lag x h (child h k 0 0)
  afterLag := lag x (h+1) k
  input i := rate x h (child h k 0 i)
  output := rate x (h+1) k
  gain := K.val ^ exponent n x h k

theorem input (m : Mode) (i : Fin n) : (fee n x h k).input i = rate x h (child h k m i) := by
  simp only [fee, rate, child_extra h k m]

theorem before (m : Mode) (i : Fin n) : (fee n x h k).before = lag x h (child h k m i) :=
  (child_lag x h k m i).symm

variable [Ladder] {n x h k}

theorem absolute (x : ℝ) (hh : h ≤ N) (hn : arity h k = n) :
    |exponent n x h k + dimmer| ≤ quantum := by
  unfold exponent
  rw [Ep.delay.sub, abs_le]
  price +defeq only [lag_round x (h+1) k, lag_round x h (child h k 0 0), balance x hh hn]

theorem fair (hc : Current) (hx : AllowedTip x) (hh : h ≤ N) (hn : arity h k = n) :
    (fee n x h k).Fair where
  lower := (rate_bounds hc hx (Nat.succ_le_succ hh) _).1
  upper := (rate_bounds hc hx (Nat.succ_le_succ hh) _).2
  delay := duration hc hx h _ _
  price _ := parent_price hc hx hh _ _
  slack := by
    have e := (abs_le.mp (absolute x hh hn)).2
    unfold exponent at e
    simp only [Tariff.shift, fee]
    price only [e, hc.dim, hc.step]
  gain := rfl

theorem calibration (hc : Current) (x : ℝ) (hh : h ≤ N) (hn : arity h k = n) :
    (fee n x h k).gain * Ep.slow 1 ∈ Set.Icc (Real.exp (-Δ)) (Real.exp Δ) := by
  have e : (fee n x h k).gain * Ep.slow 1 =
      Real.exp ((exponent n x h k + dimmer) * Real.log K.val) := by
    simp only [fee, Real.rpow_def_of_pos K.pos, dimmer, add_mul, div_mul_cancel₀ _ logK.ne',
      Real.exp_add, Real.exp_log hc.slow]
    rw [mul_comm (Real.log _)]
  rw [e]
  have bnd : |(exponent n x h k + dimmer) * Real.log K.val| ≤ Δ := by
    rw [abs_mul, abs_of_pos logK]
    exact (le_div_iff₀ logK).mp (absolute x hh hn)
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp bnd).1, Real.exp_le_exp.mpr (abs_le.mp bnd).2⟩

end

omit [Epoch] in
theorem lo0 {x : ℋ ℝ} (h : K.g.Dom (1 : ℋ ℝ) x) : K.Lo 0 x := by
  simp only [Scale.lo_iff_dom, Real.rpow_zero]
  exact h.trans (Dom.of_norm Dom.refl)

omit [Epoch] in
theorem fine_mag {g : ℋ ℝ} (h : FineGain g) : K.Mag 0 g := by
  refine ⟨bd0.mpr (Dom.of_ordinary ?_), lo0 (h.lower.of_ordinary.trans ?_)⟩
  · refine (dom_nn ?_ ?_).trans h.upper
    · evt [h.pos] with p; exact p.le
    · evt [h.pos, slow_large 1 1] with p q; exact le_mul_of_one_le_right p.le q.le
  · simpa only [mul_one] using (bd0.mp (slow_small 1)).mul_left g

section
variable [Ladder] {h n : ℕ} {k : ℋ Kind}

/-- Gain is comparable to the reciprocal of the chosen slow scale. -/
theorem fine (x : ℋ ℝ) (hh : h ≤ N) (hn : Ev (arity h k = n)) :
    FineGain (fee n x h k).gain := by
  have c : Ev ((fee n x h k).gain * Ep.slow 1 ∈ Set.Icc (Real.exp (-Δ)) (Real.exp Δ)) := by
    evt [current, hn] with hc hn; exact calibration hc x hh hn
  refine ⟨.all (Real.rpow_pos_of_pos K.pos _), ?_, ?_⟩
  · refine (dom_nn ?_ ?_).trans (Dom.const (Real.exp Δ))
    · evt [c]; exact (Real.exp_pos _).le.trans c.1
    · evt [c]; exact c.2
  · exact (cv_unit cv_const (Real.exp_pos (-Δ)).ne').trans (dom_nn (.all (Real.exp_pos _).le)
      (by evt [c]; exact c.1))

theorem legal {x : ℋ ℝ} (hx : Ev (AllowedTip x)) (hh : h ≤ N) (hn : Ev (arity h k = n)) :
    Tariff.Legal (fee n x h k) where
  fair := by evt [current, hx, hn] with hc hx hn; exact fair hc hx hh hn
  mag := fine_mag (fine x hh hn)

end

/-! ## Saturation algebra

For synchronized differential d with probe z:

* at synced base, differential d;
* along regular levels, differential proportional to the base,
  slope 3^h Re z + i Im z, plus z on Q;
* the root combines the three modes so that both components vanish.
-/

/-- Root weights per Master.2. At other nodes the modes have
identically specified children; keep one with weight one (the
symmetric 3-mode construction is used even for zero weights,
for uniformity). -/
def weight (h : ℕ) : Mode → ℂ :=
  let v := (3 : ℂ)^(h+1)
  if h = N then ![v+1, -(v+1)/2, -(v-1)/2] else ![1, 0, 0]

theorem weights_sum (h : ℕ) : ∑ m, weight h m = 1 := by
  rw [Fin.sum_univ_three]; simp only [weight]
  split
  · simp; ring
  · simp

open scoped ComplexConjugate

/-- All-cubic slope. -/
def ordinaryPart (h : ℕ) (z : ℂ) := z + (3^h - 1)/2 * (z + conj z)

/-- Desired slope at a node. -/
def slope (h : ℕ) (k : Kind) (z : ℂ) :=
  if h = N+1 then 0 else
  ordinaryPart h z + if h ≠ 0 ∧ k = .q then z else 0

/-- Contribution from a mode before weighting. -/
def vote (n h : ℕ) (k : Kind) (z : ℂ) (m : Mode) :=
  ∑ i : Fin n, Far.signAct i (slope h (child h k m i) z)

theorem slope_zero (k : Kind) (z : ℂ) : slope 0 k z = z := by simp [slope, ordinaryPart]

omit [Epoch] in
theorem ordinary_step (h : ℕ) (z : ℂ) :
    ordinaryPart (h+1) z = ordinaryPart h z + ordinaryPart h z + conj (ordinaryPart h z) := by
  simp [ordinaryPart, pow_succ, map_ofNat]
  ring

theorem vote_cubic (h : ℕ) (k : Kind) (z : ℂ) (m : Mode) :
    vote 3 h k z m =
      slope h (child h k m 0) z + slope h (child h k m 1) z + conj (slope h (child h k m 2) z) := by
  rw [vote, Fin.sum_univ_three]; rfl

theorem vote_lower {h n : ℕ} {k : Kind} (hh : h < N) (hn : arity h k = n)
    (z : ℂ) (m : Mode) :
    vote n h k z m = slope (h+1) k z := by
  have e := hh.ne
  have e' : h ≠ N+1 := by omega
  by_cases he : h = 0 ∧ k = .q
  · obtain ⟨rfl, rfl⟩ := he
    have hn : n = 4 := hn.symm
    rw [hn]
    simp [vote, Fin.sum_univ_four, Far.signAct, Far.sign, slope, ordinaryPart, e.symm]
    ring
  have hn : n = 3 := by rw [← hn]; simp [arity, he]
  rw [hn, vote_cubic]
  by_cases q : k = .q
  · have hz : h ≠ 0 := fun hz => he ⟨hz, q⟩
    simp [slope, child, q, hz, e, e', ordinary_step]
    ring
  · simp [slope, child, q, e, e', ordinary_step]

/-- Three monomial slopes at root. -/
theorem vote_root [Ladder] (k : Kind) (z : ℂ) (m : Mode) :
    vote 3 N k z m = ordinaryPart (N+1) z + ![0, z, conj z] m := by
  rw [vote_cubic]
  fin_cases m <;> simp [slope, child, N_ne, ordinary_step] <;> ring

theorem vote_step [Ladder] {h n : ℕ} {k : Kind} (hh : h ≤ N) (hn : arity h k = n) (z : ℂ) :
    ∑ m, weight h m * vote n h k z m = slope (h+1) k z := by
  obtain hh | e := hh.lt_or_eq
  · simp only [vote_lower hh hn, ← Finset.sum_mul, weights_sum, one_mul]
  subst h
  have hn : n = 3 := by rw [← hn]; simp [arity, N_ne]
  rw [hn, Fin.sum_univ_three]
  simp [vote_root, weight, slope, ordinaryPart]
  ring

/-- Desired first variation, given synchronized variation `d`. -/
def tangent (h : ℕ) (k : Kind) (d : Signal) : Signal :=
  if h = 0 then d else slope h k (probe test d) • base

theorem tangent_probe (h : ℕ) (k : Kind) (d : Signal) :
    probe test (tangent h k d) = slope h k (probe test d) := by
  cases h <;> simp [tangent, slope_zero, probe_smul, probe_base]

theorem slope_dom (h : ℕ) (k : ℋ Kind) {z : ℋ ℂ} (hz : ordinary.Dom z 1) :
    ordinary.Dom (slope h k z) 1 := by
  obtain ⟨k₀, e⟩ := Ev.exists_const k
  have hc : Continuous (slope h k₀) := by
    unfold slope ordinaryPart; split_ifs <;> fun_prop
  exact ((Twin.refl hz).map _ hc).left.congr (by evt [e]; rw [e])

theorem tangent_rapid (h : ℕ) (k : ℋ Kind) {d : ℋ Signal} (hd : Schwartz d) :
    Schwartz (tangent h k d) := by
  cases h with
  | zero => exact hd
  | succ h =>
    simpa [tangent] using base_ok.rapid.smul
      (slope_dom (h+1) k (probe_dom test_rapid hd))

/-- Desired output at base point, given final target. -/
def goal (h : ℕ) (b : Signal) : Signal := if h = N+1 then b else base

/-- Score for one saturation step. -/
def score (h : ℕ) (b : Signal) : Score :=
  ⟨test, goal (h+1) b, weight h⟩

theorem good (h : ℕ) {b : ℋ Signal} (hb : Schwartz b) (hp : Ev (Pure b)) :
    Score.Good (score h b) := by
  refine ⟨test_rapid, ?_, ?_, fun m => Dom.const (weight h m), .all (weights_sum _)⟩
  · by_cases e : h = N
    · simpa [score, goal, e] using hb
    · simpa [score, goal, e] using base_ok.rapid
  · evt [hp]
    simp only [score, goal]
    split
    · exact hp
    · exact base_ok.pure

def children (n h : ℕ) (k : Kind) (d : Signal) (m : Mode) (i : Fin n) :=
  tangent h (child h k m i) d

/-- Score delivers the desired variation. -/
theorem score_step [Ladder] {n h : ℕ} {k : Kind} (hh : h ≤ N) (hn : arity h k = n)
    (b d : Signal) :
    (score h b).slope (children n h k d) • (score h b).target = tangent (h+1) k d := by
  simp only [score, Score.slope, children, tangent_probe]
  change (∑ m, weight h m * vote n h k (probe test d) m) • goal (h+1) b = _
  rw [vote_step hh hn, tangent, ite_eq_right (Nat.add_one_ne_zero _)]
  by_cases e : h = N
  · simp [e, slope]
  · simp [goal, e]

/-! ## Guarding

Require traces down to the second saturation level, where rows
are cubic sums. Any return output (made thin) then is guarded by
the last three saturation layers.
-/

/-- Wire matrix, on wire carrying output from height h. -/
def warp (h : ℕ) : Mat 3 :=
  if h = N then kit.V else if h+1 = N then kit.U else Mat.one 3

theorem warp_unit (h : ℕ) : UnitMatrix (warp h) := by
  unfold warp
  split_ifs
  · exact kit.unitV
  · exact kit.unitU
  · exact unit_one

theorem warp_root : warp (N+1) = Mat.one 3 := by
  rw [warp, ite_eq_right (by omega), ite_eq_right (by omega)]

structure Marked (h : ℕ) (t : ℋ Turn) : Prop where
  gap : TurnGap t
  echo : Echoes t.step kit.cub
  warp : Ev ((t.gate.tx t.b).A = warp h)
  thick (_ : h ≤ N) : Ev (t.dst.thick = true)

/-- Can trace back turns to height 2, with gap, cubic spoke,
matrix and thickness data. -/
def Trace (l : ℋ Layout) : ℕ → (ℋ Socket) → Prop
  | 0, _ => True
  | h+1, s => h ≠ 0 → Behind l s (fun t => Marked (h+1) t ∧ Trace l h t.src)

namespace Trace
variable {l : ℋ Layout} {h : ℕ} {s : ℋ Socket}

theorem congr (hs : Trace l h s) {s' : ℋ Socket} (e : Ev (s = s')) : Trace l h s' := by
  cases h with
  | zero => rw [Trace]; trivial
  | succ h =>
    rw [Trace] at hs ⊢
    intro nh
    obtain ⟨g, i, hg, h⟩ := hs nh
    exact ⟨g, i, by evt [hg, e]; rwa [← e], h⟩

theorem step (hs : Trace l h s) (hh : 2 ≤ h)
    {P : (ℋ Turn) → Prop} (f : ∀ t : ℋ Turn, Ev (t.dst = s) → Marked h t →
      Trace l (h-1) t.src → P t) : Behind l s P := by
  cases h with
  | zero => omega
  | succ h =>
    rw [Trace] at hs
    obtain ⟨g, i, hg, h⟩ := hs (by omega)
    refine ⟨g, i, hg, fun a ha => ?_⟩
    obtain ⟨m, r⟩ := h a ha
    exact f _ (by evt [hg]; exact hg.2.2) m r

/-- Last triple guard if final wire thin. -/
theorem guard [Ladder] (hs : Trace l (N+1) s) (hthin : Ev (s.thick = false)) :
    Guard l s := by
  have := many
  apply Guard.before
  refine hs.step (by omega) fun r e mr tr =>
    tr.step (by omega) fun q _ mq tq =>
    tq.step (by omega) fun p _ mp _ => ?_
  refine ⟨?_, mp.gap, mq.gap, mr.gap, ?_⟩
  · evt [mp.thick (by omega), mq.thick (by omega), e, hthin] with a b e c
    exact ⟨a, b, e.symm ▸ c⟩
  · obtain ⟨d, hn, c⟩ := kit.guard.determinant (T := p.triple q r) mp.echo mq.echo mr.echo
      (by evt [mp.warp] with hu
          rw [warp, ite_eq_right (by omega), ite_eq_left (by omega)] at hu
          exact hu)
      (by evt [mq.warp] with hv
          rw [warp, ite_eq_left (by omega)] at hv
          exact hv)
    exact lo0 (cv_unit c hn).of_ordinary

end Trace

/-! ## Local recipe at one internal node -/

/-- Request for an output of a saturation layer (or sync for
h=0). In addition to the kind and ticket, carry `x` (tip
parameter, for scheduling) and the final target down from
root. -/
structure Job where
  k : Kind
  x : ℝ
  target : Signal
  ticket : Ticket

def Job.sock (j : Job) := j.ticket.sock

/-- Job well-formed. -/
structure OK (h : ℕ) (j : ℋ Job) : Prop where
  tip : Ev (AllowedTip j.x)
  target : Schwartz j.target
  pure : Ev (Pure j.target)
  fit : Ticket.Fit j.ticket (rate j.x h j.k)
  warp : Ev (j.ticket.tx.A = warp h)
  thick (_ : h ≤ N) : Ev (j.ticket.sock.thick = true)

/-- Delivered a regular and smoothing stream with guard trace. -/
structure Shipped (h : ℕ) (l : ℋ Layout) (j : ℋ Job) (u : ℋ Stream) : Prop where
  tame : Stream.Tame u
  smooth : Stream.Smooth u
  delivery : Delivers l j.ticket (lag j.x h j.k) u
  trace : Trace l h j.ticket.sock

/-- Outcome on a state `x` near seed and any variation `v`, given
variation `d` achieved (approximately) at the synchronized
output. -/
def Hit (h : ℕ) (j : ℋ Job) (u : ℋ Stream) (x v : ℋ Sheet) (d : ℋ Signal) :=
  Attains u x v (goal h j.target) (tangent h j.k d)

section
variable {h : ℕ} {j j' : ℋ Job} {u u' : ℋ Stream}

theorem OK.congr (hj : OK h j) (e : Ev (j = j')) : OK h j' where
  tip := by evt [e, hj.tip] with e ht; rwa [← e]
  target := hj.target.congr (by evt [e]; rw [e])
  pure := by evt [e, hj.pure] with e ht; rwa [← e]
  fit := hj.fit.congr (by evt [e]; rw [e]) (by evt [e]; rw [e])
  warp := by evt [e, hj.warp] with e ht; rwa [← e]
  thick hh := by evt [e, hj.thick hh] with e ht; rwa [← e]

theorem Shipped.congr {l : ℋ Layout} (hs : Shipped h l j u)
    (e : Ev (j = j')) (f : Ev (u = u')) : Shipped h l j' u' :=
  ⟨hs.tame.congr f, Stream.Smooth.congr hs.smooth f,
    hs.delivery.congr (by evt [e]; rw [e]) (by evt [e]; rw [e]) f,
    hs.trace.congr (by evt [e]; rw [e])⟩

theorem Hit.congr {x v : ℋ Sheet} {d : ℋ Signal} (hh : Hit h j u x v d)
    (e : Ev (j = j')) (f : Ev (u = u')) : Hit h j' u' x v d :=
  Attains.congr hh f (by evt [e]; rw [e]) (by evt [e]; rw [e])

end

/-- Node produced for one job; `need` generates the child jobs. -/
structure Node where
  gate : Gate
  need : Addr → Job
  run : (Addr → Stream) → Stream

/-- Routing contract for a single-output gate. `r` its address;
inputs `src` with addresses specified by `ids`. -/
structure Routes (g : Gate) (r : Addr) (ids : Addr → Addr) (dst : Socket) (src : Addr → Socket) :
    Prop where
  addr : g.addr = r
  zone : g.zone = .bank
  give : g.give = {dst}
  take (a : Addr) : g.consumes a = src a ∧ (src a).id = ids a ∧ (src a).cut = false

namespace Node

/-- Node invariant at height h+1. -/
structure Works (h : ℕ) (r : ℋ Addr) (ids : ℋ (Addr → Addr)) (j : ℋ Job) (w : ℋ Node) :
    Prop where
  routes : Ev (Routes w.gate r ids j.sock (fun a => (w.need a).sock))
  size : Ev (w.gate.ins.card ≤ Ep.slow 2)
  valid : GateValid w.gate
  need (a : ℋ Addr) (_ : Ev (a ∈ w.gate.ins)) : OK h (w.need a)
  ship {l : ℋ Layout} (mem : Ev (w.gate ∈ l)) (u : ℋ (Addr → Stream))
      (hu : ∀ a : ℋ Addr, Ev (a ∈ w.gate.ins) → Shipped h l (w.need a) (u a)) :
    Shipped (h+1) l j (w.run u)
  hit {x v : ℋ Sheet} {d : ℋ Signal} (hd : Schwartz d) (u : ℋ (Addr → Stream))
      (hu : ∀ a : ℋ Addr, Ev (a ∈ w.gate.ins) → Hit h (w.need a) (u a) x v d) :
    Hit (h+1) j (w.run u) x v d

-- For the cubic/quartic choice in Mill.

theorem Works.congr {h : ℕ} {r : ℋ Addr} {ids : ℋ (Addr → Addr)} {j : ℋ Job} {w w' : ℋ Node}
    (hw : Works h r ids j w) (e : Ev (w = w')) : Works h r ids j w' where
  routes := by evt [e, hw.routes] with e h; rwa [← e]
  size := by evt [e, hw.size] with e h; rwa [← e]
  valid := hw.valid.congr (by evt [e]; rw [e])
  need a ha := (hw.need a (by evt [ha, e]; rwa [e])).congr (by evt [e]; rw [e])
  ship mem u hu := (hw.ship (by evt [mem, e]; rwa [e]) u (fun a ha =>
    (hu a (by evt [ha, e]; rwa [← e])).congr (by evt [e]; rw [e]) (.all rfl))).congr (.all rfl)
    (by evt [e]; rw [e])
  hit hd u hu := (hw.hit hd u (fun a ha =>
    (hu a (by evt [ha, e]; rwa [← e])).congr (by evt [e]; rw [e]) (.all rfl))).congr (.all rfl)
    (by evt [e]; rw [e])

end Node

omit [Epoch] in
private theorem fine_count {g : ℋ ℝ} {c : ℋ ℕ} (hg : FineGain g)
    (hc : ordinary.Dom (g * (c : ℝ)) 1) (n : ℕ) :
    Ev (c * n ≤ Ep.slow 2) := by
  have h : ordinary.Dom (c : ℋ ℝ) (Ep.slow 1) := by
    have h₁ := hg.lower.mul_right (c : ℋ ℝ)
    have h₂ := hc.mul_right (Ep.slow 1)
    simp only [one_mul] at h₁ h₂
    exact h₁.trans (h₂.congr (.all (mul_right_comm ..)))
  obtain ⟨C, hC⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have e : Ev (m * Ep.slow 1 * n ≤ Ep.slow 2) :=
    Ep.le_slow 2 (fun f => m * f 1 * n)
  evt [hC, e]
  refine (Nat.mul_le_mul_right n ?_).trans e
  simp only [RCLike.norm_natCast, Nat.abs_cast] at hC
  exact_mod_cast hC.trans (mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg _))

/-- Setup for a node as a star at *fixed* arity. -/
structure Assembly (n : ℕ) where
  job : Job
  p : Palette n
  r : Addr
  ids : Addr → Addr

namespace Assembly
variable {n : ℕ} [NeZero n]
section
variable [Cur] (e : Assembly n) (h : ℕ)

def star : Star n :=
  ⟨e.r, fee n e.job.x h e.job.k, e.p, e.ids, e.job.ticket⟩

def sub (a : Addr) : Job where
  k := child h e.job.k (Score.mode a.tail) (Star.role n a)
  x := e.job.x
  target := e.job.target
  ticket := (e.star h).take a

theorem sub_rate (a : Addr) :
    (e.star h).fee.input (Star.role n a) = rate (e.sub h a).x h (e.sub h a).k :=
  input ..

theorem sub_lag (a : Addr) :
    (e.star h).fee.before = lag (e.sub h a).x h (e.sub h a).k :=
  before n _ _ _ _ (Star.role n a)

def node (P : Collision n) : Node :=
  ⟨(e.star h).gate P, e.sub h, (e.star h).render P⟩

end

/-- Main palette requirement: play the indicated score. -/
structure Good (e : ℋ (Assembly n)) (h : ℕ) (P : Collision n) : Prop where
  valid : OK (h+1) e.job
  bound : h ≤ N
  arity : Ev (arity h e.job.k = n)
  generic : P.Generic
  works : Score.Works (score h e.job.target) P (warp h) (e.star h).fee.gain e.p
  -- Above height 1 always cubic, so for marking turns we have a fixed template there.
  template (nh : h ≠ 0) : n = 3 ∧ HEq P kit.cub

namespace Good

variable [Ladder] {e : ℋ (Assembly n)} {h : ℕ} {P : Collision n} (g : Good e h P)
include g

omit [NeZero n] in
theorem ready : Star.Ready (e.star h) (warp h) :=
  ⟨g.valid.fit, legal g.valid.tip g.bound g.arity, g.works.ok, g.works.light⟩

theorem need (a : ℋ Addr) (ha : Ev (a ∈ (e.star h).shape.ins)) : OK h (e.sub h a) := by
  obtain ⟨wf, w⟩ := g.ready.input a ha
  exact ⟨g.valid.tip, g.valid.target, g.valid.pure,
    wf.congr (.all rfl) (.all (e.sub_rate h a)), w, fun _ => .all rfl⟩

theorem mark (nh : h ≠ 0) (a : ℋ Addr) (ha : Ev (a ∈ (e.star h).shape.ins)) :
    Marked (h+1) ((e.star h).turn P a) := by
  obtain ⟨rfl, eq⟩ := g.template nh
  cases eq
  refine ⟨g.ready.gap g.generic _ ha, g.ready.echoes g.generic _ ha, g.valid.warp, fun hh => ?_⟩
  evt [g.ready.sends g.generic, g.valid.thick hh] with send thick
  change (((e.star h).gate _).sends []).thick = true
  rw [send.2]; exact thick

theorem ship {l : ℋ Layout} (mem : Ev ((e.star h).gate P ∈ l)) (u : ℋ (Addr → Stream))
    (hu : ∀ a : ℋ Addr, Ev (a ∈ (e.star h).shape.ins) → Shipped h l (e.sub h a) (u a)) :
    Shipped (h+1) l e.job ((e.star h).render P u) := by
  have ht := fun a ha => (hu a ha).tame
  refine ⟨g.ready.tame g.generic ht,
    g.ready.smooth g.generic ht (fun a ha => (hu a ha).smooth),
    g.ready.delivers g.generic ht mem ?_, ?_⟩
  · intro a ha
    exact ((hu a ha).delivery.congr (.all rfl)
      (.all (e.sub_lag h a).symm) (.all rfl)).fed (.all rfl)
  · rw [Trace]
    intro nh
    exact g.ready.behind g.generic mem fun a ha => ⟨g.mark nh a ha, (hu a ha).trace⟩

/-- Jet correctness for one compiler step. -/
theorem hit {x v : ℋ Sheet} {d : ℋ Signal} (hd : Schwartz d) (u : ℋ (Addr → Stream))
    (hu : ∀ a : ℋ Addr, Ev (a ∈ (e.star h).shape.ins) → Hit h (e.sub h a) (u a) x v d) :
    Hit (h+1) e.job ((e.star h).render P u) x v d := by
  have c := g.ready.cast g.generic
  -- Score attainment on the prescribed input jets: common base, variations per child.
  apply Attains.congr (g.works.attains c.performance (good h g.valid.target g.valid.pure)
    base_ok.rapid (.all probe_base) (children n h e.job.k d)
    (fun _ _ => tangent_rapid _ _ hd) _) (.all rfl) (.all rfl)
  · have hh := g.bound
    evt [g.arity] with hn
    exact score_step hh hn _ _
  -- Those prescriptions hold by assumption on the children.
  · intro k hk i
    apply Attains.congr (hu ((e.star h).shape.leaf k i) (c.input hk i)) (.all rfl)
    · have hh := g.bound; evt []
      rw [goal, ite_eq_right (by omega)]
    · evt []
      simp only [children, sub, Star.index, Star.tail]

theorem node : Node.Works h e.r e.ids e.job (e.node h P) where
  routes := by
    evt [g.ready.give g.generic] with give
    exact ⟨rfl, rfl, give, fun _ => ⟨rfl, rfl, rfl⟩⟩
  size := by
    evt [fine_count (fine e.job.x g.bound g.arity) g.ready.light.count n] with size
    exact (e.star h).shape.card_ins.trans size
  valid := g.ready.valid g.generic
  need := g.need
  ship := g.ship
  hit := g.hit

end Good
end Assembly

/-- Single-node compiler: arity hidden from consumers. -/
abbrev Mill := ℕ → Addr → (Addr → Addr) → Job → Node

def Mill.Good (m : ℋ Mill) :=
  ∀ h : ℕ, h ≤ N → ∀ (r : ℋ Addr) (ids : ℋ (Addr → Addr)) (j : ℋ Job), OK (h+1) j →
    Node.Works h r ids j (m h r ids j)

namespace Mill

def assemble [Cur] {n : ℕ} (P : Collision n) (c : Composer n) (h : ℕ)
    (r : Addr) (ids : Addr → Addr) (j : Job) : Assembly n :=
  ⟨j, (score h j.target).palette c P (warp h) (fee n j.x h j.k).gain, r, ids⟩

def regular [Cur] {n : ℕ} [NeZero n] (P : Collision n) (c : Composer n) : Mill :=
  fun h r ids j => (assemble P c h r ids j).node h P

private theorem regular_ok [Ladder] {n : ℕ} [NeZero n] {P : Collision n} (hp : P.Generic)
    (hn : P.coeff (fun _ => .pos) .pos ≠ 0) {c : ℋ (Composer n)} (hc : Composer.Good c)
    {h : ℕ} (hh : h ≤ N) (ht : h ≠ 0 → n = 3 ∧ HEq P kit.cub)
    (r : ℋ Addr) (ids : ℋ (Addr → Addr)) (j : ℋ Job) (hj : OK (h+1) j)
    (ha : Ev (arity h j.k = n)) :
    Node.Works h r ids j (regular P c h r ids j) := by
  have g : Assembly.Good (assemble P c h r ids j) h P :=
    ⟨hj, hh, ha, hp, Score.works hp.toOk hn (warp_unit h) hc (fine _ hh ha)
      (good h hj.target hj.pure), ht⟩
  exact g.node

def run [Cur] (c : Composer 3) (q : Composer 4) : Mill :=
  fun h r ids j =>
    if h = 0 ∧ j.k = .q then regular kit.quart q h r ids j
    else regular kit.cub c h r ids j

/-- Compiler from rank-one synthesis. -/
theorem exists_good [Ladder] (hr : RankOne) : ∃ m : ℋ Mill, Good m := by
  obtain ⟨c, hc⟩ := hr 3
  obtain ⟨q, hq⟩ := hr 4
  refine ⟨run c q, fun h hh r ids j hj => ?_⟩
  by_cases e : Ev (h = 0 ∧ j.k = .q)
  · have eh : h = 0 := Ev.const_iff.mp (Ev.and_iff.mp e).1
    exact (regular_ok kit.quart_generic kit.quart_nonzero hq hh
      (fun ne => (ne eh).elim) r ids j hj (by evt [e]; rw [arity, ite_eq_left e])).congr
      (by evt [e]; rw [run, ite_eq_left e])
  · have e := Ev.not_iff.mpr e
    exact (regular_ok kit.cub_generic cub_nonzero hc hh
      (fun _ => ⟨rfl, .rfl⟩) r ids j hj (by evt [e]; rw [arity, ite_eq_right e])).congr
      (by evt [e]; rw [run, ite_eq_right e])

end Mill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Program
