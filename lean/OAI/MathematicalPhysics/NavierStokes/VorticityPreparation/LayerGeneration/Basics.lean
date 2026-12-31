module
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets
public import OAI.Analysis.VectorCalculus.Definition


open OAI.Analysis.AsymptoticField OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Real

namespace VorticityPreparation.LayerGeneration

/-! ## Numerics -/

namespace TierBudgets

variable (p : TierBudgets)

/-- Number of doublings (even). -/
def rounds : ℕ := 2 * ⌈50 * log (p.tierBudget 150000)⌉₊

/-- Number of amplifier modules per round (even). -/
def modules : ℕ := 2 * ⌈90 * log p.E / log p.κ⌉₊

/-- Extremely slowly growing "absolute" constant. Fits amplitude contraction budget. -/
def hard : ℝ := log p.κ / log (p.tierBudget 159999)

/-- Row pitch H. Use integer pitch to simplify carrier shifts through tilts. -/
def stripe : ℝ := (⌈p.V ^ (0.25 : ℝ)⌉₊ : ℕ)

/-- x bandwidth in Cartesian scrub. -/
abbrev scrubK := p.tierBudget 190000

/-- Transverse bandwidth (also y heat). -/
def scrubB := p.κ ^ (0.982 : ℝ)

/-- F in amplifier shear. -/
def ampFreq := p.κ ^ 2

/-- Physical distance the pilots are slid in the *negative* x direction. -/
abbrev pilotDist := p.tierBudget 35000

attribute [trop_rule] scrubB.eq_1 ampFreq.eq_1

end TierBudgets

namespace Purify

variable {p : TierBudgets}

/-- Additional scale parameters fixed geometrically. -/
structure Setting (p : TierBudgets) where
  /-- Cell length. -/
  h : ℝ
  /-- Common gain from communication. -/
  μ : ℝ

/-- Raw communication scale before tuning by `b`. -/
def Setting.N0 (s : Setting p) := p.a * p.V ^ 2 * s.h ^ 3

/-- Per-module ideal gain. -/
def Setting.A (s : Setting p) := Real.exp (-Real.log s.μ / (p.modules : ℝ))

/-- Signal level after `i` modules in a given amplifier chain. -/
def Setting.level (s : Setting p) (i : ℕ) := s.μ * s.A ^ i

attribute [trop_rule] Setting.N0.eq_1

structure PitchOK (p : TierBudgets) (h : ℝ) : Prop where
  hmin : p.V ^ (-2 / 3 : ℝ) * p.E / p.tierBudget 159000 ≤ h
  hmax : h ≤ p.V ^ (-2 / 3 : ℝ) * p.E * p.tierBudget 159000

structure LegalPath (s : Setting p) : Prop extends PitchOK p s.h where
  μmin : s.N0 * p.b ^ 2 / p.tierBudget 130000 ≤ s.μ
  μmax : s.μ ≤ s.N0 * p.b ^ 2 * p.tierBudget 130000

/-! ## Fields and axes -/

/-- Impulse/`curl` pair (in cell units). -/
structure Pair where
  m : R3 → R3
  W : R3 → R3

def Pair.get (z : Pair) : Bool → R3 → R3
  | false => z.m
  | true => z.W

/-- Label to sign, e.g. for the two diagonal tilt signs. -/
def face (s : Bool) : ℝ := if s then -1 else 1

lemma face_abs (b) : |face b| = 1 := by cases b <;> simp [face]

lemma norm_face (b) : ‖face b‖ = 1 := face_abs b

lemma face_sq (b) : face b ^ 2 = 1 := by rw [← sq_abs, face_abs, one_pow]

lemma face_not (b) : face (!b) = -face b := by cases b <;> simp [face]

lemma face_xor (a b) : face (xor a b) = face a * face b := by
  cases a <;> cases b <;> simp [face]

/- Diagonal axes for communication. -/
def qaxis (s : Bool) : R3 := (√2)⁻¹ • !₂[-face s, 1, 0]
def paxis (s : Bool) : R3 := (√2)⁻¹ • !₂[1, face s, 0]

/- r,t coordinate indices for amplifier shear. -/
def rx (odd : Bool) : Fin 3 := if odd then 2 else 1
def tx (odd : Bool) : Fin 3 := if odd then 1 else 2

/-! ## Schedule -/

inductive Shear
  | mask
  | tilt (odd : Bool)
  | amplify (odd : Bool)
  | slide
  deriving DecidableEq

inductive Op
  /-- Cartesian scrub. -/
  | scrub
  /-- y heat. -/
  | heat
  /-- Final torus Y heat. -/
  | finish
  /-- Two communications together. -/
  | talk
  /-- A shear stroke (with its two halves). -/
  | shear (kind : Shear)
  deriving DecidableEq

/-- Number doublings `j` from 0. Each consists of one sorter followed
by the amplifier modules numbered `i` from 0. -/
inductive Stage
  | load
  | sort (j : ℕ)
  | amp (j i : ℕ)
  | finish
  deriving DecidableEq

/-- Oddness flag. -/
def oddFlag (i : ℕ) : Bool := i % 2 == 1

lemma odd_zero : oddFlag 0 = false := rfl

lemma odd_step (i : ℕ) : oddFlag (i + 1) = !(oddFlag i) := by
  unfold oddFlag
  rw [Bool.eq_not_iff]
  simp; omega

lemma odd_even {i : ℕ} (hi : Even i) : oddFlag i = false := by
  simp [oddFlag, Nat.even_iff.mp hi]

def Stage.ops : Stage → List Op
  | .load => [.scrub]
  | .sort j => [.scrub, .shear .mask, .heat, .shear (.tilt (oddFlag j)), .talk, .heat]
  | .amp _ i => [.scrub, .shear (.amplify (oddFlag i)), .scrub]
  | .finish => [.shear .slide, .scrub, .finish]

/-- Total number of stages (including load and finish). -/
def count (p : TierBudgets) := p.rounds * (p.modules + 1) + 2

def Stage.index (p : TierBudgets) : Stage → ℕ
  | .load => 0
  | .sort j => j * (p.modules + 1) + 1
  | .amp j i => j * (p.modules + 1) + i + 2
  | .finish => count p - 1

def Stage.Valid (p : TierBudgets) : Stage → Prop
  | .load => True
  | .sort j => j < p.rounds
  | .amp j i => j < p.rounds ∧ i < p.modules
  | .finish => True

def duration (p : TierBudgets) : ℝ := 0.02 / count p
def tick (p : TierBudgets) (i : ℕ) : ℝ := 0.18 + i * duration p
def Stage.lo (p : TierBudgets) (g : Stage) : ℝ := tick p (g.index p)
def Stage.hi (p : TierBudgets) (g : Stage) : ℝ := tick p (g.index p + 1)
def Stage.width (p : TierBudgets) (g : Stage) : ℝ := duration p / g.ops.length
def Stage.time (p : TierBudgets) (g : Stage) (k : ℕ) : ℝ := g.lo p + k * g.width p

lemma count_pos (p : TierBudgets) : 0 < count p := Nat.succ_pos _

lemma duration_pos (p : TierBudgets) : 0 < duration p :=
  div_pos (by norm_num) (Nat.cast_pos.mpr (count_pos p))

lemma tick_lt (p : TierBudgets) : StrictMono (tick p) := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (duration_pos p)) _

lemma tick_zero (p : TierBudgets) : tick p 0 = 0.18 := by
  rw [tick, Nat.cast_zero, zero_mul, add_zero]

lemma tick_count (p : TierBudgets) : tick p (count p) = 0.2 := by
  rw [tick, duration, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (count_pos p).ne')]
  norm_num

namespace Stage
variable {p : TierBudgets} {g : Stage}

lemma Valid.index_lt (hg : g.Valid p) : g.index p < count p := by
  cases g with
  | load => exact count_pos p
  | sort j =>
    exact Nat.succ_lt_succ ((Nat.mul_le_mul_right _ (Nat.le_of_lt hg)).trans_lt (Nat.lt_succ_self _))
  | amp j i =>
    have h := Nat.mul_le_mul_right (p.modules + 1) hg.1
    rw [Nat.succ_mul] at h
    exact Nat.add_lt_add_right
      ((Nat.add_lt_add_left (Nat.lt_succ_of_lt hg.2) _).trans_le h) _
  | finish => exact Nat.sub_lt (count_pos p) (Nat.succ_pos _)

def locate (p : TierBudgets) : ℕ → Stage
  | 0 => .load
  | n + 1 =>
    let j := n / (p.modules + 1)
    if j < p.rounds then
      match n % (p.modules + 1) with
      | 0 => .sort j
      | i + 1 => .amp j i
    else .finish

lemma locate_index (hg : g.Valid p) : locate p (g.index p) = g := by
  cases g with
  | load => rfl
  | sort j =>
    simp only [locate, index, Nat.mul_div_cancel _ (Nat.succ_pos _), Nat.mul_mod_left,
      ite_eq_left (show j < p.rounds from hg)]
  | amp j i =>
    have hi := Nat.succ_lt_succ hg.2
    rw [index, show j * (p.modules + 1) + i + 2 = (p.modules + 1) * j + (i + 1) + 1 by
      rw [Nat.mul_comm]; rfl]
    simp only [locate, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hi, Nat.add_zero,
      ite_eq_left hg.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  | finish =>
    change locate p (p.rounds * (p.modules + 1) + 1) = _
    simp only [locate, Nat.mul_div_cancel _ (Nat.succ_pos _), ite_eq_right (Nat.lt_irrefl _)]

lemma index_inj {g' : Stage} (hg : g.Valid p) (hg' : g'.Valid p)
    (h : g.index p = g'.index p) : g = g' := by rw [← locate_index hg, h, locate_index hg']

lemma index_surj {n} (hn : n < count p) : ∃ g : Stage, g.Valid p ∧ g.index p = n := by
  match n with
  | 0 => exact ⟨.load, trivial, rfl⟩
  | n + 1 =>
    obtain h | h := Nat.lt_or_eq_of_le (show n ≤ p.rounds * (p.modules + 1)
      from Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hn))
    · let j := n / (p.modules + 1)
      have hj : j < p.rounds := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr h
      have hmod := Nat.mod_lt n (Nat.succ_pos p.modules)
      have hdiv : j * (p.modules + 1) + n % (p.modules + 1) = n := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod ..
      cases hi : n % (p.modules + 1) with
      | zero =>
        rw [hi, Nat.add_zero] at hdiv
        exact ⟨.sort j, hj, congrArg Nat.succ hdiv⟩
      | succ i =>
        rw [hi] at hmod hdiv
        exact ⟨.amp j i, ⟨hj, Nat.lt_of_succ_lt_succ hmod⟩, congrArg Nat.succ hdiv⟩
    · exact ⟨.finish, trivial, congrArg Nat.succ h.symm⟩

variable (p g)

lemma length_pos : 0 < g.ops.length := by
  cases g <;> exact Nat.succ_pos _

lemma length_le : g.ops.length ≤ 6 := by
  cases g <;> simp [ops]

lemma width_pos : 0 < g.width p :=
  div_pos (duration_pos p) (Nat.cast_pos.mpr g.length_pos)

lemma time_zero : g.time p 0 = g.lo p := by
  rw [time, Nat.cast_zero, zero_mul, add_zero]

lemma time_succ (k : ℕ) : g.time p (k + 1) = g.time p k + g.width p := by
  rw [time, time, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

lemma time_end : g.time p g.ops.length = g.hi p := by
  rw [time, width, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr g.length_pos.ne'), lo, hi,
    tick, tick, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

lemma time_mono : StrictMono (g.time p) := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (g.width_pos p)) _

end Stage

/-- Stage-boundary index after load or sorter or amplifier module,
addressed by frequency stage number and amplification count.
Valid with `j ≤ p.rounds`, `i ≤ p.modules`; at `j=0` use
`i=p.modules` only. -/
def beat (p : TierBudgets) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, i => (Stage.amp j i).index p

lemma beat_full (p : TierBudgets) (j : ℕ) :
    beat p j p.modules = (Stage.sort j).index p := by
  cases j with
  | zero => simp [beat, Stage.index]
  | succ j =>
    rw [beat, Stage.index, Stage.index, Nat.succ_mul]
    rfl

lemma beat_finish (p : TierBudgets) : beat p p.rounds p.modules = Stage.finish.index p := by
  rw [beat_full]; rfl

/-! ## Row convention

Data are in the first seat (`false`); each seat also has pilots. Centers
below specify core of half-width .01 in phase.
-/

def pilotRow (b : Bool) : ℝ := if b then 0.75 else 0.32
def dataRow : ℝ := 0.2

/-- Row phase near target, within `r`. -/
def InRow (p : TierBudgets) (u r : ℝ) (x : R3) : Prop :=
  ∃ j : ℤ, |x 1 / p.stripe - j - u| ≤ r

/-! ## Carrier list -/

structure ListOK (p : TierBudgets) (Λ : Finset ℝ) : Prop where
  zero : 0 ∈ Λ
  neg : ∀ {k}, k ∈ Λ → -k ∈ Λ
  gap : ∀ {k l}, k ∈ Λ → l ∈ Λ → k ≠ l → p.κ ^ 3 ≤ |k - l|
  size : ∀ {k}, k ∈ Λ → |k| ≤ p.tierBudget 170000

/-- Starting frequency in cycles. Round by an odd version of floor,
so opposite modes start on opposite frequencies. -/
def seed (p : TierBudgets) (k : ℝ) : ℤ :=
  let x := k / (2 ^ p.rounds * (2 * π)) / 2
  ⌊x⌋ - ⌊-x⌋

/-- Current nominal angular frequency, after `j` doublings, on behalf of target mode `k`.
Doubles exactly; after all doublings is within cash(150002) of k (`Tuned.off`). -/
def carrier (p : TierBudgets) (j : ℕ) (k : ℝ) : ℝ :=
  2 ^ j * (2 * π) * seed p k

lemma carrier_step (p : TierBudgets) (j : ℕ) (k : ℝ) :
    carrier p (j + 1) k = 2 * carrier p j k := by
  rw [carrier, carrier, pow_succ']
  simp only [mul_assoc]

@[simp]
lemma carrier_zero (p : TierBudgets) (j : ℕ) : carrier p j 0 = 0 := by
  simp [carrier, seed]

@[simp]
lemma carrier_neg (p : TierBudgets) (j : ℕ) (k : ℝ) :
    carrier p j (-k) = -carrier p j k := by
  have h : seed p (-k) = -seed p k := by
    rw [seed, seed, neg_div, neg_div]; simp
  rw [carrier, carrier, h, Int.cast_neg, mul_neg]

lemma carrier_lattice (p : TierBudgets) (j : ℕ) (k : ℝ) :
    ∃ n : ℤ, carrier p j k = n * (2 * π) := by
  refine ⟨2 ^ j * seed p k, ?_⟩
  simp only [carrier, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [mul_right_comm]

/-- Carrier admissible for a packet: zero or high, bounded, on the lattice. -/
structure Snapped (p : TierBudgets) (k : ℝ) : Prop where
  hi : |k| ≤ p.tierBudget 170001
  lo : k ≠ 0 → p.κ ^ (2.999 : ℝ) ≤ |k|
  lattice : ∃ n : ℤ, k = n * (2 * Real.pi)

/-- Schedule of snapped carriers. -/
structure SnapTrack (p : TierBudgets) (k : ℝ) : Prop where
  snapped {j} (hj : j ≤ p.rounds) : Snapped p (carrier p j k)
  zero {j} : carrier p j k = 0 ↔ k = 0

/-!
## Scale estimates

In particular:

* `rounds_base`, `rounds_cap`. We can afford many doublings,
  still paying for the dyadic itself out of tier 150001.
* `off`, `size`, `gap`. Carrier offsets and separation.
* `gain`. Balancing the amplifier chain: rate between
  `κ ^ 0.1` and `κ ^ 0.2` compensates for the communication fee.
* `modules_fee`. Even a tier 159999 loss on *each* module of
  a chain is affordable out of a little power of 1/`b` (here 1/`D`).
* `hard_big`, `hard_run`. Charging an absolute loss on each
  stage (even through all chains of all modules) is affordable in the
  same sense. We budget this as `p.hard`, growing arbitrarily large
  on sufficiently funded banks.

The last two claims use that

* log(1/`D`) is a little multiple of log `E`,
* modules ≈ 181 · log `E` / log `κ`,
* (modules fee) log(cash(159999)) / log `κ` is tiny,
* (whole run) rounds is tiny compared to log of cash(159999),
  and log(hard) ≤ hard = log `κ` / log of cash(159999).
-/

namespace Tuned

variable (p : TierBudgets)

private lemma big (i) : 1 ≤ log (p.tierBudget i) := by
  have h : (2 : ℝ) ^ 2 ≤ p.tierBudget i := by payfund []
  refine le_trans ?_ (log_le_log (by norm_num) h)
  rw [log_pow]
  norm_num
  lintrop [one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]

private lemma pos (i) : 0 < log (p.tierBudget i) := zero_lt_one.trans_le (big p i)

private lemma tiny : log p.E ≤ p.tierBudget 0 := by
  rw [log_le_iff_le_exp (p.pos _), ← p.bond_eq]
  payfund []

private lemma tall {C} (hp : p.Rich C) {i j} (hij : i < j) :
    C * log (p.tierBudget i) ≤ log (p.tierBudget j) := by
  rw [← log_rpow (p.pos _)]
  exact log_le_log (rpow_pos_of_pos (p.pos _) _) (hp.steep hij)

private lemma jump (i j) (hij : i < j := by decide) :
    1e30 * log (p.tierBudget i) ≤ log (p.tierBudget j) :=
  tall p p.guaranty hij

variable {p}

private lemma hard_rich {B} (h : p.Rich B) : B ≤ p.hard :=
  (le_div_iff₀ (pos p _)).mpr (tall p h (by decide))

lemma hard_big (B) : ∀ᶠ p in funded, B ≤ p.hard :=
  (rich B).mono fun _ hp => hard_rich hp

lemma hard_lo : 2 ≤ p.hard :=
  le_trans (by norm_num) (hard_rich p.guaranty)

private lemma et (p : TierBudgets) : log p.κ ≤ log p.E := log_le_log (p.pos _) (by payfund [])

end Tuned

open Tuned in
lemma hard_le (p : TierBudgets) : p.hard ≤ p.tierBudget 0 := by
  rw [TierBudgets.hard]
  pay [tiny p, big p 159999, et p]

@[trop_rule]
lemma hard_price (p : TierBudgets) : Tropical.Trop.Trigger p.hard
    (1e30 ≤ p.hard ∧ p.hard ≤ p.tierBudget 0) :=
  ⟨Tuned.hard_rich p.guaranty, hard_le p⟩

namespace Tuned

lemma rounds_even : Even p.rounds := even_two_mul _
lemma modules_even : Even p.modules := even_two_mul _

private lemma rounds (p : TierBudgets) :
    100 * log (p.tierBudget 150000) ≤ p.rounds ∧ p.rounds ≤ 102 * log (p.tierBudget 150000) := by
  rw [TierBudgets.rounds, Nat.cast_mul, Nat.cast_ofNat]
  have h : 0 ≤ 50 * log (p.tierBudget 150000) := by pay [big p 150000]
  constructor
  · lintrop [Nat.le_ceil (50 * log (p.tierBudget 150000))]
  · lintrop [Nat.ceil_lt_add_one h, big p 150000]

lemma rounds_pos : 0 < p.rounds :=
  Nat.cast_pos (α := ℝ) |>.mp (by pay [rounds p, big p 150000])

lemma rounds_cap : (2 : ℝ) ^ p.rounds ≤ p.tierBudget 150001 := by
  rw [← log_le_log_iff (by positivity) (p.pos _), log_pow]
  pay [rounds p, log_le_self (by norm_num : (0 : ℝ) ≤ 2), jump p 150000 150001, big p 150000]

lemma rounds_base : p.tierBudget 150000 ≤ (1.1 : ℝ) ^ p.rounds := by
  rw [← log_le_log_iff (p.pos _) (by positivity), log_pow]
  have ht : 1 / 16 ≤ log 1.1 :=
    le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))
  pay [ht, rounds p]

private lemma modules (p : TierBudgets) :
    180 * log p.E ≤ p.modules * log p.κ ∧ p.modules * log p.κ ≤ 182 * log p.E := by
  rw [TierBudgets.modules, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  have h0 : 0 ≤ 90 * log p.E / log p.κ := by pay [big p 160000, et p]
  have h := pos p 160000
  constructor
  · lintrop [(div_le_iff₀ h).mp (Nat.le_ceil (90 * log p.E / log p.κ))]
  · have g := (le_div_iff₀ h).mp (sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one h0).le)
    rw [sub_mul, one_mul] at g
    lintrop [g, et p]

private lemma mpos (p : TierBudgets) : 0 < (p.modules : ℝ) := by pay [modules p, big p 230000]

lemma modules_pos : 0 < p.modules := Nat.cast_pos.mp (mpos p)

lemma tiny_count : (count p : ℝ) ≤ p.tierBudget 2 := by
  rw [count]; push_cast
  payfund [rounds p, modules p, big p 160000, tiny p, jump p 150000 230000]

private lemma purse (p : TierBudgets) : log p.D = -(1e-20 * log p.E) := by
  rw [TierBudgets.D, TierBudgets.b, TierBudgets.T, log_rpow (by payfund []),
    log_rpow (by payfund []), log_rpow (p.pos _)]
  ring

lemma modules_fee : p.tierBudget 159999 ^ p.modules ≤ p.D⁻¹ := by
  rw [← log_le_log_iff (pow_pos (p.pos _) _) (by payfund []), log_pow,
    log_inv, purse, neg_neg]
  pay [modules p, jump p 159999 160000, big p 159999, big p 230000]

lemma hard_run : p.hard ^ count p ≤ p.D ^ (-1e-12 : ℝ) := by
  have h : 0 < p.hard := by pay [hard_lo (p := p)]
  rw [← log_le_log_iff (pow_pos h _) (by payfund []), log_pow,
    log_rpow (by payfund []), purse, neg_mul_neg]
  have g := log_le_self h.le
  rw [TierBudgets.hard] at g ⊢
  rw [count]; push_cast
  pay [g, rounds p, modules p, big p 150000, et p,
    jump p 150000 150001, jump p 150001 159999, jump p 159999 160000]

section
variable {s : Setting p} (hs : LegalPath s)
include hs

private lemma interval : p.E ^ (-28 : ℝ) ≤ s.μ ∧ s.μ ≤ p.E ^ (-26 : ℝ) := by
  constructor
  · payfund [hs.hmin, hs.μmin]
  payfund [hs.hmin, hs.hmax, hs.μmax]

lemma positive : 0 < s.μ := by payfund [(interval hs).1]

lemma level_last : s.level p.modules = 1 := by
  rw [Setting.level, Setting.A, ← exp_nat_mul,
    mul_div_cancel₀ _ (mpos p).ne', exp_neg, exp_log (positive hs),
    mul_inv_cancel₀ (positive hs).ne']

lemma gain : p.κ ^ (0.1 : ℝ) ≤ s.A ∧ s.A ≤ p.κ ^ (0.2 : ℝ) := by
  have h : log (p.E ^ (-28 : ℝ)) ≤ log s.μ := log_le_log (by payfund []) (interval hs).1
  have g := log_le_log (positive hs) (interval hs).2
  rw [log_rpow (p.pos _)] at h g
  rw [Setting.A, rpow_def_of_pos (p.pos _), rpow_def_of_pos (p.pos _),
    exp_le_exp, exp_le_exp, le_div_iff₀' (mpos p), div_le_iff₀' (mpos p),
    ← mul_assoc, ← mul_assoc]
  constructor
  · lintrop [g, (modules p).2, pos p 230000]
  lintrop [h, (modules p).1, pos p 230000]

end

/-! Carrier bounds -/

lemma off (k : ℝ) : |carrier p p.rounds k - k| ≤ p.tierBudget 150002 := by
  let c : ℝ := 2 ^ p.rounds * (2 * π)
  have hc : 0 < c := by unfold c; positivity
  have h : |(seed p k : ℝ) - k / c| ≤ 1 := by
    suffices ∀ x : ℝ, |((⌊x / 2⌋ - ⌊-(x / 2)⌋ : ℤ) : ℝ) - x| ≤ 1 from this _
    intro x
    rw [abs_le, Int.cast_sub]
    exact ⟨by lintrop [Int.floor_le (-(x / 2)), Int.lt_floor_add_one (x / 2)],
      by lintrop [Int.floor_le (x / 2), Int.lt_floor_add_one (-(x / 2))]⟩
  have g : c ≤ p.tierBudget 150002 := by
    unfold c
    payfund [rounds_cap (p := p), pi_le_four, pi_pos]
  refine le_trans ?_ g
  conv_lhs => rhs; rhs; rw [← mul_div_cancel₀ k hc.ne']
  rw [carrier, ← mul_sub, abs_mul, abs_of_pos hc]
  exact mul_le_of_le_one_right hc.le h

private lemma delta {j} {k l} :
    |carrier p j k - carrier p j l| = 2 ^ j * |carrier p 0 k - carrier p 0 l| := by
  simp only [carrier, pow_zero, mul_assoc, one_mul]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]

section
variable {Λ : Finset ℝ} (h : ListOK p Λ)
include h

lemma size {j} (hj : j ≤ p.rounds) {k} (hk : k ∈ Λ) :
    |carrier p j k| ≤ p.tierBudget 170001 := by
  have ht : |carrier p j k| ≤ |carrier p p.rounds k| := by
    have : |carrier p j k - carrier p j 0| ≤ |carrier p p.rounds k - carrier p p.rounds 0| := by
      rw [delta, delta (j := p.rounds)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (abs_nonneg _)
    rwa [carrier_zero, carrier_zero, sub_zero, sub_zero] at this
  refine ht.trans ?_
  rw [← sub_add_cancel (carrier p p.rounds k) k]
  refine (abs_add_le _ _).trans ?_
  payfund [off (p := p) k, h.size hk]

lemma gap (j : ℕ) {k l} (hk : k ∈ Λ) (hl : l ∈ Λ) (hne : k ≠ l) :
    p.κ ^ (2.999 : ℝ) ≤ |carrier p j k - carrier p j l| := by
  have mono : |carrier p p.rounds k - carrier p p.rounds l| ≤
      2 ^ p.rounds * |carrier p j k - carrier p j l| := by
    rw [delta, delta (j := j)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (by norm_num))) (by positivity)
  payfund [mono, off (p := p) k, off (p := p) l, rounds_cap (p := p), h.gap hk hl hne,
    abs_sub_le k (carrier p p.rounds k) l,
    abs_sub_le (carrier p p.rounds k) (carrier p p.rounds l) l,
    abs_sub_comm k (carrier p p.rounds k)]

lemma schedule {k} (hk : k ∈ Λ) : SnapTrack p k := by
  have hg j (hne : k ≠ 0) : p.κ ^ (2.999 : ℝ) ≤ |carrier p j k| := by
    simpa using gap h j hk h.zero hne
  constructor
  · exact fun hj => ⟨size h hj hk, fun hne => hg _ (by rintro rfl; simp at hne),
      carrier_lattice ..⟩
  intro j
  constructor
  · intro h0; by_contra hne
    have ht := hg j hne
    rw [h0, abs_zero] at ht
    payfund [ht]
  rintro rfl; exact carrier_zero ..

lemma few : (Λ.card : ℝ) ≤ p.tierBudget 170001 := by
  let r := p.tierBudget 170000
  have low {k} (hk : k ∈ Λ) : 0 ≤ k + r := neg_le_iff_add_nonneg.mp (abs_le.mp (h.size hk)).1
  have g : Λ.card ≤ (Finset.Iic ⌊2 * r⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun k => ⌊k + r⌋₊)
    · intro k hk
      apply Finset.mem_Iic.mpr
      apply Nat.floor_mono
      rw [two_mul]
      exact add_le_add_left (abs_le.mp (h.size hk)).2 _
    · intro k hk l hl he
      change ⌊k + r⌋₊ = ⌊l + r⌋₊ at he
      by_contra ne
      have ht : |k - l| < 1 := by
        have he' := congrArg (Nat.cast (R := ℝ)) he
        rw [abs_lt]
        constructor <;>
          lintrop [Nat.floor_le (low hk), Nat.floor_le (low hl),
            Nat.lt_floor_add_one (k + r), Nat.lt_floor_add_one (l + r), he']
      payfund [ht, h.gap hk hl ne]
  rw [Nat.card_Iic] at g
  refine (Nat.cast_le (α := ℝ)).mpr g |>.trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  payfund [Nat.floor_le (by payfund [] : 0 ≤ 2 * r)]

end

private lemma stripe : p.stripe ≤ 2 * p.V ^ (0.25 : ℝ) := by
  refine (Nat.ceil_lt_add_one (by payfund [])).le.trans ?_
  payfund []

@[trop_rule]
lemma stripe_price (p : TierBudgets) : Tropical.Trop.Trigger p.stripe
    (p.V ^ (0.25 : ℝ) ≤ p.stripe ∧ p.stripe ≤ 2 * p.V ^ (0.25 : ℝ)) :=
  ⟨Nat.le_ceil _, stripe⟩

end Tuned

lemma rowBound_enlarge {a b u} {X Y : R3} {k : ℤ}
    (hx : |X 1 / p.stripe - k - u| ≤ a)
    (h : |Y 1 - X 1| ≤ 2000) (he : 0.001 + a ≤ b) :
    |Y 1 / p.stripe - k - u| ≤ b := by
  rw [show Y 1 / p.stripe - k - u =
      (Y 1 - X 1) / p.stripe + (X 1 / p.stripe - k - u) by rw [sub_div]; abel]
  refine (abs_add_le ..).trans ((add_le_add ?_ hx).trans he)
  payfund [h]

lemma InRow.enlarge {a b u} {X Y : R3} (hx : InRow p u a X)
    (h : |Y 1 - X 1| ≤ 2000) (he : 0.001 + a ≤ b) : InRow p u b Y :=
  hx.imp fun _ hk => rowBound_enlarge hk h he

end Purify
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
