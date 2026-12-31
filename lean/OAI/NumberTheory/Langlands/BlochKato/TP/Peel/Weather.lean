module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Toll

/-!
# AV Peel: schedule

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Real

/-- Parameters the estimates need not be uniform in:
* gauge cost exponent C;
* code price L;
* base multiplier A;
* column count d.
-/
structure Climate where
  C : ℝ
  L : ℕ
  A : ℝ
  d : ℕ
  c2 : 2 ≤ C
  l2 : 2 ≤ L
  a1 : 1 ≤ A

/-- Parameters we need uniformity in:
* frequency n;
* depth h;
* y width goal μ;
* cost tuning H;
* pitch θ;
* spectator volume σ (cost multiplier).
-/
structure Weather extends Climate where
  n : ℕ
  h : ℕ
  μ : ℝ
  H : ℝ
  θ : ℝ
  σ : ℝ
  depth : 1 ≤ h
  pos : 0 < μ
  small : μ ≤ 1
  tune : 0 ≤ H
  pitch : √h * exp (n/4:ℝ) ≤ θ
  nn : 0 ≤ σ

/-- Block of digit p (exactly digits p with (i−1)² ≤ p < i² at stage i,
for i ≥ 1; terminal stage i=0 for tail only). -/
def block (p : ℕ) : ℕ := Nat.sqrt p + 1

lemma block_pos (p) : 0 < block p := Nat.succ_pos _

lemma block_mono : Monotone block :=
  fun _ _ e => Nat.add_le_add_right (Nat.sqrt_le_sqrt e) _

lemma lower_square (p) : (block p - 1)^2 ≤ p := by
  simpa [block, pow_two] using Nat.sqrt_le p

lemma upper_square (p) : p < (block p)^2 := by
  simpa [block, pow_two] using Nat.lt_succ_sqrt p

lemma square_shift {i p} (hi : i ≤ block p) :
    (i+1:ℝ)^2 ≤ 2*p+8 := by
  refine (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr hi) le_rfl) _).trans ?_
  have l : ((Nat.sqrt p:ℕ):ℝ)^2 ≤ p := by
    exact_mod_cast (show (Nat.sqrt p)^2 ≤ p by simpa [pow_two] using Nat.sqrt_le p)
  rw [block, Nat.cast_add, Nat.cast_one]
  linarith only [l, sq_nonneg ((Nat.sqrt p:ℕ) - (2:ℝ))]

namespace Climate

variable (c : Climate)

lemma cp : 0 < c.C := lt_of_lt_of_le (by norm_num) c.c2
lemma lp : 0 < (c.L:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) c.l2
lemma l1 : 1 ≤ (c.L:ℝ) := by exact_mod_cast (show 1 ≤ c.L from (by decide : 1 ≤ 2).trans c.l2)
lemma ap : 0 < c.A := zero_lt_one.trans_le c.a1

/-! ### Coefficients -/

/-- Seam trim parameter. -/
def δ := 1 / (4*(c.L:ℝ)^2)

def shape := 2 * ((c.L:ℝ)+1) / c.δ

lemma δp : 0 < c.δ := by have := c.lp; unfold δ; positivity
lemma shape_p : 0 < c.shape := by have := c.δp; unfold shape; positivity

/-- Slow-growth rate in stage cost tuning. -/
def η := 1 / (5000*c.C)

lemma ηp : 0 < c.η := by have := c.cp; unfold η; positivity

/-- Digits lead to this multiple of (i+1) service calls. -/
def count := 2*(c.d:ℝ)+4

lemma count_p : 0 < c.count := by unfold count; positivity

/-- Bit price prefactor allowance in log-radius.
Will absorb k^(1/1000). -/
def offset := 4*c.A*(c.L:ℝ) + 200*(c.L:ℝ)^2 + 10

/-- Stage offset, pays linear growth of number of calls. -/
def B := 25*(3*c.C + 2*c.count + 10)

/-- Cost tail starting at i. -/
def tail (i : ℕ) := ∑' j : ℕ,
  let z := ((j+i:ℕ):ℝ)
  z^23 * exp (-c.η*z)

/-- Uniform rate in both cost and radius estimates. -/
def rate := max (2*c.B^2 + c.offset)
  (c.C*c.shape*c.L*c.count*c.tail 1)

lemma slack : 4*c.A ≤ c.offset - 10 := by
  unfold offset
  linarith only [le_mul_of_one_le_right (by have := c.ap; positivity : 0 ≤ 4*c.A) c.l1,
    sq_nonneg (c.L:ℝ)]

lemma offset_one : 1 ≤ c.offset := by linarith only [c.slack, c.ap]

lemma positive : 0 < c.rate :=
  lt_of_lt_of_le (add_pos_of_nonneg_of_pos (by positivity)
    (zero_lt_one.trans_le c.offset_one)) (le_max_left ..)

end Climate

def idx (i : ℕ) := (i:ℝ)+1

lemma idx_one (i) : 1 ≤ idx i := le_add_of_nonneg_left (by positivity)
lemma idx_pos (i) : 0 < idx i := zero_lt_one.trans_le (idx_one i)

namespace Weather

variable (w : Weather)

def q : ℕ := 2^(20*w.n)

def last := block (40*w.n)

lemma stage {p} (hp : p < 40*w.n) : block p ≤ w.last := block_mono hp.le

def unit := (w.q:ℝ) * w.θ / √w.h

/-- Desired bound (for q times target). -/
def ball := w.unit * exp (w.rate * (1+w.H)^2)

def cost := w.rate * w.σ * w.h * exp (-w.H)

/-- Tail input radius. -/
def fringe := w.A * w.θ / √w.h

/-- Column input radius through k. -/
def tendril (k : ℕ) := w.A * w.θ * exp ((k:ℝ)^(1/1000:ℝ))

/-- Input error radius. -/
def error := w.q * exp (w.n/10:ℝ)

lemma h1 : 1 ≤ (w.h:ℝ) := by exact_mod_cast w.depth
lemma hp : 0 < (w.h:ℝ) := zero_lt_one.trans_le w.h1

lemma q1 : 1 ≤ (w.q:ℝ) := by
  exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 2)

lemma lower : √w.h ≤ w.θ :=
  (le_mul_of_one_le_right (by positivity)
    (one_le_exp (by positivity))).trans w.pitch

lemma theta : 1 ≤ w.θ :=
  (by simpa using sqrt_le_sqrt w.h1 : 1 ≤ √w.h).trans w.lower

lemma unit_lower : w.q * exp (w.n/4:ℝ) ≤ w.unit := by
  rw [unit, le_div_iff₀ (sqrt_pos.mpr w.hp), mul_assoc, mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left w.pitch (by positivity)

lemma unit_pos : 0 < w.unit :=
  (mul_pos (zero_lt_one.trans_le w.q1) (exp_pos _)).trans_le w.unit_lower

lemma fringe_one : 1 ≤ w.fringe := (one_le_div (sqrt_pos.mpr w.hp)).mpr
  (w.lower.trans (le_mul_of_one_le_left (zero_le_one.trans w.theta) w.a1))

lemma tendril_one (k) : 1 ≤ w.tendril k :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w.a1 w.theta)
    (one_le_exp (by positivity))

lemma error_one : 1 ≤ w.error :=
  one_le_mul_of_one_le_of_one_le w.q1 (one_le_exp (by positivity))

/-! ### Schedule -/

def fee (i : ℕ) := (w.L:ℝ)*w.h*(i:ℝ)^20

def width (i : ℕ) := w.shape * w.h * (idx i)^22

def part (i : ℕ) := 1 - w.δ / idx i

/-- Base cost. -/
def pebble := w.C*w.shape*w.L*w.σ*w.h*exp (-w.H)

/-- Log-radius bank. After step i the allowance becomes bank(i).
The quadratic drop budgets for the sequence of reclaim losses.
The linear refund at the end budgets for summing a block of bits,
without charging this full cost on the carry. -/
def bank (z : ℝ) :=
  log w.unit + w.rate * (1+w.H)^2 -
    (z/50 + w.B*(1+w.H))^2 + 2*(w.count*z - 3)

def toll (i : ℕ) : Toll where
  many := w.count*idx i - 3
  tick := 1+w.H + w.η*idx i
  pay := w.pebble*((idx i)^22 * exp (-w.η*idx i))
  c := w.pebble*w.count*w.tail (i+2)
  r := w.bank (idx i)

end Weather

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
