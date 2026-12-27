module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Estimates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Typecheck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop

/-!
# Parameters and bootstrap estimates for script iteration

The list `Wall` collects inequalities for sufficiently large scale n.
This file defines the structural stack invariant and its basic consequences.
We deliberately separate this invariant from the step's *energy*
checkpoint: the former handles the slow uniform growth of local complexity,
the latter is the mechanism reducing the actual internal communication.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

namespace Clock
variable (p : Params)

/-- Round count (~20 a n). -/
def rounds := logS p.n 0 0 0 (20*p.a)

/-- The final energy-radius scale. -/
def base := (p.T * p.P) / 2^(p.s+30)

/-- Scale with i rounds remaining. -/
def radius (i : ℕ) := 2^i * base p

/-- A bound on tick/base. Fixed before choosing the precision rate R
of the templates, independently of n. -/
def ratio (c k s : ℕ) := c*k * 2^(s+30)

/-- Precision multiplier in applications of batch replacement. -/
def rate (τ K : ℕ) := 16*K + 4*τ

/-- Trim threshold at scale X in regular steps. -/
def trim (τ X : ℕ) := τ*X + 8*tick p

/-- Unit for counting rows. -/
def length := p.S / p.Q

/-- Start and ceiling of growth counter. -/
def seed := hpow p.n (1/10000)
def peak := hpow p.n (1/1000)

/-- Growth counter after i steps. -/
def growth (τ i : ℕ) := boost τ ^ i * seed p

/-- Unit for counting possible public tags. -/
def vault := 2 ^ memBits p

/-- Unit test-budget for one step. -/
def toll (b : Board) (τ : ℕ) := b.tier (τ + 512)
end Clock
open Clock

/-- Regular range of parameters. τ is the structural bound for every
rule in the script; K/R/M depend on other fixed constants (esp. K depends
on s,c), not n. The maximum number of steps allowed here is τ times
the round count.

All comparisons are natural-number inequalities. -/
structure Wall (p : Params) (b : Board) (τ K R M : ℕ) : Prop where
  big : 16 ≤ τ
  rate_ok : Expansion.rate (τ^4) (rate τ K) τ ≤ R
  overhead : M ≤ p.w
  start : fixture τ ≤ seed p
  stop : growth p τ (τ * rounds p) ≤ peak p
  time : τ * rounds p + 1 ≤ tick p
  high : τ * (τ * rounds p) ≤ p.rHi
  radius : 128*τ*p.S ≤ Clock.radius p (rounds p)
  base_pos : 1 ≤ base p
  tick_lo : base p ≤ tick p
  tick_hi : tick p ≤ K * base p
  mass : M * (peak p * length p * p.q) * τ ≤ base p
  keys : p.h ^ (τ^2) ≤ 2 ^ seed p
  slots : 8 * peak p ≤ p.portCount
  counter : peak p ≤ memBits p
  fast : boost τ * peak p * p.w ≤ p.wordMax
  mem : memBits p ≤ p.wordMax
  word : p.wordMax ≤ p.h
  bits : p.rLo + p.rHi + p.rW + 1 ≤ seed p
  packed : length p * p.Q = p.S
  fits : p.H ≤ p.S
  lanes : seed p ≤ p.H
  gates : p.H^12 ≤ 2 ^ seed p
  header : peak p * vault p + 1 < 2^p.headerBits
  few : (2*p.S^2 + 1) *
    2^(memBits p * (peak p^3 * length p * p.q)) ≤ 2 ^ tick p
  tasks : 4 * (peak p^3 * length p) * p.q * hpow p.n (15/100) ≤ p.T * p.P
  privateCost :
    2^(p.s+5) * (4 * (peak p^3 * length p) *
      (p.portCount * (p.q * memBits p))) ≤ base p
  finalCost : 2^(p.s+10) * base p ≤ p.T * p.P
  planner : 16 * peak p * toll b τ ≤ p.compressCost
  texts : b.H ≤ vault p
  room : PlateRoom p b
  highSlots : 2 ^ p.rHi ≤ b.H
  board_rows : peak p^3 * length p ≤ b.M
  board_word : p.h ≤ b.H
  board_trim : trim p τ (Clock.radius p (rounds p)) < 2 ^ b.H
  board_stat : p.statMax < 2 ^ b.H

variable {p : Params} {b : Board} {τ K R M i X : ℕ} {P : Type} {s : Stack p P}

/-- Number of steps completed is within the overall time bound. -/
structure Day (p : Params) (b : Board) (τ K R M i : ℕ) : Prop extends Wall p b τ K R M where
  now : i ≤ τ * rounds p


/-- Uniform invariant at a given step count i. -/
structure Safe (b : Board) (τ i : ℕ) (s : Stack p P) : Prop where
  degree : s.shape.d ≤ τ
  possible : Nonempty (Grid s.shape)
  high : s.shape.h ≤ p.rHi
  remaining : p.rHi ≤ s.shape.h + τ * i
  pins : Nat.card P ≤ length p
  slots : Nat.card s.Z ≤ growth p τ i
  rows : rowCount s.shape ≤ growth p τ i * length p
  storage : Nat.card s.log.V ≤ growth p τ i ^ 3 * length p
  tags : Nat.card s.log.H ≤ growth p τ i * vault p
  plays : s.Plays b (growth p τ i * toll b τ)
  widths (ω e) : (s.n ω).w e ≤ growth p τ i * p.w
  keys : Support (Device.keys s.n) (2 ^ growth p τ i)
  power (ω) : (s.e ω).natAbs < b.cap 10

/-- Energy invariant. -/
structure Stack.Met (s : Stack p P) (u : Checkpoint) (X : ℕ) : Prop where
  degree : s.shape.d = u.d
  holds : ∀ ω, u.Holds X s.shape (s.n ω).w

lemma Stack.Met.trim {u : Checkpoint} {r : ℕ} (h : s.Met u X) : (s.trim r).Met u X :=
  ⟨h.degree,fun _ => h.holds _⟩


/-! ## Consequences -/

lemma Clock.growth_step (p : Params) (τ i : ℕ) :
    growth p τ (i+1) = boost τ * growth p τ i := by
  rw [growth,pow_succ',mul_assoc,growth]

namespace Wall
variable (w : Wall p b τ K R M)
include w

lemma day (now : i ≤ τ * rounds p) : Day p b τ K R M i := ⟨w,now⟩
lemma zero : Day p b τ K R M 0 := w.day (Nat.zero_le _)

lemma growth_mono : Monotone (growth p τ) :=
  fun _ _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold boost; trop [w.big]) h)

lemma seed_le (i) : seed p ≤ growth p τ i := by
  simpa [growth] using w.growth_mono (Nat.zero_le i)

lemma fixed_le (i) : fixture τ ≤ growth p τ i := w.start.trans (w.seed_le i)

lemma seedBig : τ ^ 32 ≤ seed p := (boost_le_fixture _).trans w.start

lemma seedPeak : seed p ≤ peak p := (w.seed_le _).trans w.stop

lemma board_peak : peak p ≤ b.H := w.counter.trans (w.mem.trans (w.word.trans w.board_word))
lemma board_τ : τ ≤ b.H := by trop [w.big,w.seedBig,w.seedPeak,w.board_peak]

lemma length_pos : 0 < length p := by
  trop [w.packed,w.fits,w.lanes,w.seedBig,w.big]

lemma length_board : length p ≤ b.M := by
  trop [w.board_rows,w.big,w.seedBig,w.seedPeak]

lemma vault_board : vault p ≤ b.L := by
  trop [w.header,w.room.header,w.big,w.seedBig,w.seedPeak]

end Wall

lemma inExp_card (p : Params) : Nat.card p.InExp = 2*p.S^2 + 1 := by
  rw [Nat.card_eq_fintype_card]
  simp [Params.InExp,Params.ExpRange]
  rw [← Int.natCast_pow]; omega

namespace Day
variable (d : Day p b τ K R M i)
include d

omit d in
lemma prev (d : Day p b τ K R M (i+1)) : Day p b τ K R M i :=
  d.day ((Nat.le_succ _).trans d.now)

lemma ceiling : growth p τ i ≤ peak p := (d.growth_mono d.now).trans d.stop
lemma growth_board : growth p τ i ≤ b.H := d.ceiling.trans d.board_peak
lemma bits_ok : growth p τ i ≤ memBits p := d.ceiling.trans d.counter

lemma headroom : Headroom p τ (growth p τ i) M where
  big := d.big
  fixed := d.fixed_le i
  width := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ d.ceiling))
    (d.fast.trans d.word)
  keys := d.keys.trans (Nat.pow_le_pow_right (by decide) (d.seed_le i))
  overhead := d.overhead

variable (h : Safe b τ i s)
include h

lemma storage : Nat.card s.log.V ≤ peak p ^ 3 * length p :=
  h.storage.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left d.ceiling _))

lemma logSmall : Nat.card s.log.V ≤ b.M :=
  (d.storage h).trans d.board_rows

lemma few_stack : s.Few := by
  have k := (show s.log.Plays _ _ _ _ _ from h.plays).cert.card
  rw [Nat.card_eq_fintype_card, inExp_card] at k
  exact k.trans (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (d.storage h))))) d.few)

lemma rows : rowCount s.shape ≤ peak p * length p :=
  h.rows.trans (Nat.mul_le_mul_right _ d.ceiling)

lemma rows_board : rowCount s.shape ≤ b.M := by
  trop [d.rows h, d.big,d.seedBig,d.seedPeak,d.board_rows]

lemma small : Small b s.shape where
  degree := h.degree.trans d.board_τ
  high := by
    rw [Nat.card_eq_fintype_card, Binary.card]
    exact (Nat.pow_le_pow_right (by decide) h.high).trans d.highSlots
  low := d.room.low
  base := (base_card_le _).trans (d.rows_board h)

lemma width (ω e) : (s.n ω).w e ≤ p.wordMax := by
  have one : 1 ≤ boost τ := by unfold boost; trop [d.big]
  trop [h.widths ω e,d.ceiling,d.fast]

lemma mass_cost : M * s.shape.a * τ ≤ base p := by
  rw [← rowCount_mul]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (d.rows h)))) d.mass
end Day

lemma Day.enough_high (d : Day p b τ K R M (i+1)) (h : Safe b τ i s) :
    τ ≤ s.shape.h := by
  have g := (Nat.mul_le_mul_left τ d.now).trans d.high
  rw [Nat.mul_succ] at g
  have := h.remaining
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
