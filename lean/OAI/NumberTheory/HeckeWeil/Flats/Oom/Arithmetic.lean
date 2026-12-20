module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom.FM
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

/-- Definitionally opaque identity; useful to keep potential costly
natural-number computation in definitional equality stuck
(e.g. `x ^ shield 10000`). -/
def shield (n : ℕ) : ℕ :=
  (Classical.choice (show Nonempty { x // x = n } from ⟨⟨n, rfl⟩⟩)).val

theorem shield_eq (n : ℕ) : shield n = n :=
  (Classical.choice (show Nonempty { x // x = n } from ⟨⟨n, rfl⟩⟩)).property

/-- Zero or a power of two. -/
def Binary (x : ℕ) : Prop := x = 0 ∨ ∃ n : ℕ, x = 2 ^ n

theorem Binary.mul {x y : ℕ} (h : Binary x) (g : Binary y) : Binary (x * y) := by
  rcases h with rfl | ⟨m, rfl⟩
  · exact .inl (zero_mul y)
  rcases g with rfl | ⟨n, rfl⟩
  · exact .inl (mul_zero _)
  exact .inr ⟨m + n, (pow_add ..).symm⟩

theorem Binary.pow {x : ℕ} (k : ℕ) (h : Binary x) : Binary (x ^ k) := by
  rcases h with rfl | ⟨m, rfl⟩
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact .inr ⟨0, by simp⟩
    · exact .inl (zero_pow hk.ne')
  exact .inr ⟨m * k, (pow_mul ..).symm⟩

theorem Binary.div {x y : ℕ} (h : Binary x) (g : Binary y) : Binary (x / y) := by
  rcases h with rfl | ⟨m, rfl⟩
  · exact .inl (Nat.zero_div y)
  rcases g with rfl | ⟨n, rfl⟩
  · exact .inl (Nat.div_zero _)
  rcases lt_or_ge m n with h | h
  · exact .inl (Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) h))
  exact .inr ⟨_, Nat.pow_div h (by decide)⟩

theorem Binary.dvd {x y : ℕ} (h : Binary x) (g : Binary y)
    (hx : 0 < x) (hxy : x ≤ y) : x ∣ y := by
  rcases h with rfl | ⟨m, rfl⟩
  · omega
  rcases g with rfl | ⟨n, rfl⟩
  · simp
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hxy)

namespace Oom

def V (n : ℕ) : ℝ := n
def L (n : ℕ) : ℝ := if n = 0 then -1 else Real.logb 2 n

theorem L_zero : L 0 = -1 := by simp [L]

theorem L_pos {x : ℕ} (hx : 0 < x) : L x = Real.logb 2 x := ite_eq_right hx.ne'

theorem L_nonneg {x : ℕ} (hx : 0 < x) : 0 ≤ L x := by
  rw [L_pos hx]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ x from hx))

theorem strictMono_L : StrictMono L := by
  intro x y h
  have hy : 0 < y := by omega
  rcases x.eq_zero_or_pos with rfl | hx
  · rw [L_zero]; linarith [L_nonneg hy]
  rw [L_pos hx, L_pos hy]
  exact Real.strictMonoOn_logb (by norm_num)
    (by simp [hx]) (by simp [hy]) (by exact_mod_cast h)

theorem L_le {x y : ℕ} (h : x ≤ y) : L x ≤ L y := strictMono_L.monotone h

theorem L_floor (x : ℕ) : -1 ≤ L x := L_zero ▸ L_le (Nat.zero_le x)

theorem L_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : L (x * y) = L x + L y := by
  rw [L_pos (by positivity), L_pos hx, L_pos hy, Nat.cast_mul,
    Real.logb_mul (by positivity) (by positivity)]

theorem L_pow {x : ℕ} (hx : 0 < x) (k : ℕ) : L (x ^ k) = k * L x := by
  rw [L_pos (by positivity), L_pos hx, Nat.cast_pow, Real.logb_pow]

theorem L_two : L 2 = 1 := by
  rw [L_pos (by decide)]
  norm_num [Real.logb]

theorem L_two_pow (k : ℕ) : L (2 ^ k) = k := by rw [L_pow (by decide), L_two, mul_one]


-- Clauses as functions of missed literals. N misses a non-strict literal
-- (row ≥ 0); S misses a strict literal (row > 0).
local syntax "drow(" term (";" term "," term)* ")" : term
local macro_rules
  | `(drow($c $[; $k, $x]*)) => do
    let mut row ← `(dotZ)
    for (ki, xi) in (k.zip x).reverse do row ← `(dot $ki $xi $row)
    `(dot $c dotU $row)

local syntax "N(" term (";" term "," term)* ")" : term
local macro_rules | `(N($c $[; $k, $x]*)) => `(Miss false drow($c $[; $k, $x]*))
local syntax "S(" term (";" term "," term)* ")" : term
local macro_rules | `(S($c $[; $k, $x]*)) => `(Miss true drow($c $[; $k, $x]*))

local macro "rows" : tactic =>
  `(tactic|
    (simp only [miss_true, miss_false, dot_eq, dotU_eq, dotZ_eq, V, Int.cast_neg,
        Int.cast_one, Int.cast_zero, Int.cast_natCast]
     repeat' apply And.intro
     all_goals intros))

namespace Laws

theorem V_floor (x : ℕ) : N(0; 1, V x) → False := by
  rows
  linarith [Nat.cast_nonneg (α := ℝ) x]

theorem V_le (x y : ℕ) (h : x ≤ y) :
    N(0; -1, V x; 1, V y) → False := by
  rows
  linarith [(Nat.cast_le (α := ℝ)).2 h]

theorem V_lt (x y : ℕ) (h : x < y) :
    N(-1; -1, V x; 1, V y) → False := by
  rows
  have k : (x : ℝ) + 1 ≤ y := by exact_mod_cast (show x + 1 ≤ y from h)
  linarith

theorem V_num (x n : ℕ) (h : x = n) :
    (N((n : Int); -1, V x) → False) ∧
    (N(-(n : Int); 1, V x) → False) := by
  subst x; rows <;> linarith

theorem V_add_up (x y z : ℕ) (h : z = x + y) :
    N(0; -1, V z; 1, V x; 1, V y) → False := by
  subst z; rows; linarith [Nat.cast_add (R := ℝ) x y]

theorem V_add_lo (x y z : ℕ) (h : z = x + y) :
    N(0; 1, V z; -1, V x; -1, V y) → False := by
  subst z; rows; linarith [Nat.cast_add (R := ℝ) x y]

theorem V_sub_up (x y z : ℕ) (h : z = x - y) :
    N(0; -1, V z; 1, V x; -1, V y) → N(0; -1, V z) → False := by
  rcases le_total y x with k | k
  · have : (z : ℝ) + (y : ℝ) = x := by exact_mod_cast (show z + y = x by omega)
    rows; linarith
  · have : (z : ℝ) = 0 := by exact_mod_cast (show z = 0 by omega)
    rows; linarith

theorem V_sub_lo (x y z : ℕ) (h : z = x - y) :
    N(0; 1, V z; -1, V x; 1, V y) → False := by
  have : (x : ℝ) ≤ (z : ℝ) + y := by exact_mod_cast (show x ≤ z + y by omega)
  rows; linarith

theorem V_mul_r_up (x y z : ℕ) (h : z = x * y) (n : ℕ) (e : y = n) :
    N(0; -1, V z; (n : Int), V x) → False := by
  subst z; subst n; rows; linarith [Nat.cast_mul (α := ℝ) x y]

theorem V_mul_r_lo (x y z : ℕ) (h : z = x * y) (n : ℕ) (e : y = n) :
    N(0; 1, V z; -(n : Int), V x) → False := by
  subst z; subst n; rows; linarith [Nat.cast_mul (α := ℝ) x y]

theorem V_mul_l_up (x y z : ℕ) (h : z = y * x) (n : ℕ) (e : y = n) :
    N(0; -1, V z; (n : Int), V x) → False := by
  subst z; subst n; rows; linarith [Nat.cast_mul (α := ℝ) y x]

theorem V_mul_l_lo (x y z : ℕ) (h : z = y * x) (n : ℕ) (e : y = n) :
    N(0; 1, V z; -(n : Int), V x) → False := by
  subst z; subst n; rows; linarith [Nat.cast_mul (α := ℝ) y x]

theorem V_div_up (x y z : ℕ) (h : z = x / y) (n : ℕ) (e : y = n) (p : decide (0 < n) = true) :
    N(0; -(n : Int), V z; 1, V x) → False := by
  have hp := of_decide_eq_true p
  have r : (z : ℝ) * n ≤ x := by
    rw [h, e]
    exact_mod_cast Nat.div_mul_le_self x n
  rows; linarith

theorem V_div_lo (x y z : ℕ) (h : z = x / y) (n : ℕ) (e : y = n) (p : decide (0 < n) = true) :
    S((n : Int); (n : Int), V z; -1, V x) → False := by
  have hp := of_decide_eq_true p
  have r : (x : ℝ) < (z : ℝ) * n + n := by
    rw [h, e]
    exact_mod_cast (show x < x / n * n + n by
      have := Nat.div_add_mod x n
      rw [Nat.mul_comm n] at this
      have := Nat.mod_lt x hp
      omega)
  rows; linarith

theorem L_base (x : ℕ) :
    N(1; 1, L x) → False := by
  rows; linarith [L_floor x]

theorem L_leRow (x y : ℕ) (h : x ≤ y) :
    N(0; -1, L x; 1, L y) → False := by
  rows; linarith [L_le h]

theorem L_ltRow (x y : ℕ) (h : x < y) :
    (S(0; -1, L x; 1, L y) → False) ∧
    (N(0; 1, L y) → False) := by
  rows
  · linarith [strictMono_L h]
  · linarith [L_nonneg (show 0 < y by omega)]

theorem L_max_up (x y z : ℕ) (h : z = max x y) :
    N(0; -1, L z; 1, L x) → N(0; -1, L z; 1, L y) → False := by
  rcases (show z = x ∨ z = y by omega) with e | e <;> rw [e] <;> rows <;> linarith

theorem L_max_lo (x y z : ℕ) (h : z = max x y) :
    (N(0; 1, L z; -1, L x) → False) ∧
    (N(0; 1, L z; -1, L y) → False) := by
  have hx : x ≤ z := by omega
  have hy : y ≤ z := by omega
  rows
  · linarith [L_le hx]
  · linarith [L_le hy]

theorem L_min_up (x y z : ℕ) (h : z = min x y) :
    (N(0; -1, L z; 1, L x) → False) ∧
    (N(0; -1, L z; 1, L y) → False) := by
  have hx : z ≤ x := by omega
  have hy : z ≤ y := by omega
  rows
  · linarith [L_le hx]
  · linarith [L_le hy]

theorem L_min_lo (x y z : ℕ) (h : z = min x y) :
    N(0; 1, L z; -1, L x) → N(0; 1, L z; -1, L y) → False := by
  rcases (show z = x ∨ z = y by omega) with e | e <;> rw [e] <;> rows <;> linarith

theorem V_max_up (x y z : ℕ) (h : z = max x y) :
    N(0; -1, V z; 1, V x) → N(0; -1, V z; 1, V y) → False := by
  rcases (show z = x ∨ z = y by omega) with e | e <;> rw [e] <;> rows <;> linarith

theorem V_max_lo (x y z : ℕ) (h : z = max x y) :
    (N(0; 1, V z; -1, V x) → False) ∧
    (N(0; 1, V z; -1, V y) → False) := by
  have hx : x ≤ z := by omega
  have hy : y ≤ z := by omega
  rows
  · linarith [(Nat.cast_le (α := ℝ)).2 hx]
  · linarith [(Nat.cast_le (α := ℝ)).2 hy]

theorem V_min_up (x y z : ℕ) (h : z = min x y) :
    (N(0; -1, V z; 1, V x) → False) ∧
    (N(0; -1, V z; 1, V y) → False) := by
  have hx : z ≤ x := by omega
  have hy : z ≤ y := by omega
  rows
  · linarith [(Nat.cast_le (α := ℝ)).2 hx]
  · linarith [(Nat.cast_le (α := ℝ)).2 hy]

theorem V_min_lo (x y z : ℕ) (h : z = min x y) :
    N(0; 1, V z; -1, V x) → N(0; 1, V z; -1, V y) → False := by
  rcases (show z = x ∨ z = y by omega) with e | e <;> rw [e] <;> rows <;> linarith

theorem L_zeroRow (x : ℕ) (h : x = 0) :
    N(-1; -1, L x) → False := by
  subst x; rows; linarith [L_zero]

theorem L_num_up (x k : ℕ) (h : x = k) (n : ℕ) (p : decide (k ≤ 2 ^ n) = true) :
    N((n : Int); -1, L x) → False := by
  subst x; rows
  linarith [L_le (of_decide_eq_true p), L_two_pow n]

theorem L_num_lo (x k : ℕ) (h : x = k) (n : ℕ) (p : decide (2 ^ n ≤ k) = true) :
    N(-(n : Int); 1, L x) → False := by
  subst x; rows
  linarith [L_le (of_decide_eq_true p), L_two_pow n]

theorem L_double (x : ℕ) : L (2 * x) ≤ L x + 1 := by
  rcases x.eq_zero_or_pos with rfl | hx
  · simp
  rw [L_mul (by decide) hx, L_two, add_comm]

theorem L_add_up (x y z : ℕ) (h : z = x + y) :
    (N(1; -1, L z; 1, L x) → N(1; -1, L z; 1, L y) → False) ∧
    (N(0; -1, L z; 1, L x) → N(0; 1, L y) → False) ∧
    (N(0; -1, L z; 1, L y) → N(0; 1, L x) → False) := by
  rows
  · rcases le_total x y with c | c
    · linarith [L_le (show z ≤ 2 * y by omega), L_double y]
    · linarith [L_le (show z ≤ 2 * x by omega), L_double x]
  · rcases y.eq_zero_or_pos with e | d
    · linarith [L_le (show z ≤ x by omega)]
    · linarith [L_nonneg d]
  · rcases x.eq_zero_or_pos with e | d
    · linarith [L_le (show z ≤ y by omega)]
    · linarith [L_nonneg d]

theorem L_add_lo (x y z : ℕ) (h : z = x + y) :
    (N(0; 1, L z; -1, L x) → False) ∧
    (N(0; 1, L z; -1, L y) → False) := by
  rows
  · linarith [L_le (show x ≤ z by omega)]
  · linarith [L_le (show y ≤ z by omega)]

theorem L_mulRow_up (x y z : ℕ) (h : z = x * y) :
    (N(0; -1, L z; 1, L x; 1, L y) → N(-1; -1, L z) → False) ∧
    (N(-1; -1, L z) → N(0; 1, L x) → False) ∧
    (N(-1; -1, L z) → N(0; 1, L y) → False) := by
  by_cases hz : z = 0
  · rw [hz]
    rows <;> linarith [L_zero]
  rw [h] at hz
  have hx : 0 < x := Nat.pos_of_ne_zero (left_ne_zero_of_mul hz)
  have hy : 0 < y := Nat.pos_of_ne_zero (right_ne_zero_of_mul hz)
  subst z
  rows
  · linarith [L_mul hx hy]
  · linarith [L_nonneg hx]
  · linarith [L_nonneg hy]

theorem L_mulRow_lo (x y z : ℕ) (h : z = x * y) :
    N(0; 1, L z; -1, L x; -1, L y) → N(-1; -1, L x) → N(-1; -1, L y) → False := by
  subst z
  rows
  rcases x.eq_zero_or_pos with rfl | hx
  · linarith [L_zero]
  rcases y.eq_zero_or_pos with rfl | hy
  · linarith [L_zero]
  linarith [L_mul hx hy]

theorem L_powRow_up (x y z : ℕ) (h : z = x ^ y) (n : ℕ) (e : y = n) (p : decide (0 < n) = true) :
    N(0; -1, L z; (n : Int), L x) → N(-1; -1, L z) → False := by
  subst z; subst y; rows
  rcases x.eq_zero_or_pos with rfl | hx
  · have e := zero_pow (M₀ := ℕ) (of_decide_eq_true p).ne'
    linarith [L_zero, congrArg L e]
  linarith [L_pow hx n]

theorem L_powRow_lo (x y z : ℕ) (h : z = x ^ y) (n : ℕ) (e : y = n) (p : decide (0 < n) = true) :
    N(0; 1, L z; -(n : Int), L x) → False := by
  subst z; subst y; rows
  rcases x.eq_zero_or_pos with rfl | hx
  · have hp : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from of_decide_eq_true p)
    have e : (n : ℝ) * L 0 = -(n : ℝ) := by rw [L_zero]; ring
    linarith [L_floor (0 ^ n)]
  linarith [L_pow hx n]

theorem L_powTwo_up (x z : ℕ) (h : z = 2 ^ x) :
    N(0; -1, L z; 1, V x) → False := by
  subst z; rows; linarith [L_two_pow x]

theorem L_powTwo_lo (x z : ℕ) (h : z = 2 ^ x) :
    N(0; 1, L z; -1, V x) → False := by
  subst z; rows; linarith [L_two_pow x]

theorem L_sub_up (x y z : ℕ) (h : z = x - y) :
    (N(0; -1, L z; 1, L x) → False) ∧
    (N(-1; -1, L z) → S(0; 1, L x; -1, L y) → False) := by
  rows
  · linarith [L_le (show z ≤ x by omega)]
  · rcases lt_or_ge y x with k | k
    · linarith [strictMono_L k]
    · have : z = 0 := by omega
      linarith [L_zero, congrArg L this]

theorem L_sub_lo (x y z : ℕ) (h : z = x - y) :
    (N(1; 1, L z; -1, L x) → S(1; -1, L x; 1, L y) → False) ∧
    (N(0; 1, L z) → N(0; -1, L x; 1, L y) → False) := by
  rows
  · rcases lt_or_ge x (2 * y) with k | k
    · linarith [strictMono_L k, L_double y]
    · linarith [L_le (show x ≤ 2 * z by omega), L_double z]
  · rcases lt_or_ge y x with k | k
    · linarith [L_nonneg (show 0 < z by omega)]
    · linarith [L_le k]

theorem L_div_up (x y z : ℕ) (h : z = x / y) :
    (N(0; -1, L z; 1, L x; -1, L y) → N(-1; -1, L z) → False) ∧
    (N(0; -1, L z; 1, L x) → False) ∧
    (N(-1; -1, L z) → N(0; 1, L x; -1, L y) → False) := by
  have r := L_le (show z ≤ x by rw [h]; exact Nat.div_le_self ..)
  rcases z.eq_zero_or_pos with hz | hz
  · rows <;> linarith [L_zero, congrArg L hz]
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro e; rw [e, Nat.div_zero] at h; omega)
  have r' := L_le (show z * y ≤ x by rw [h]; exact Nat.div_mul_le_self ..)
  rw [L_mul hz hy] at r'
  have := L_nonneg hz
  rows <;> linarith

theorem L_div_lo (x y z : ℕ) (h : z = x / y) :
    (N(1; 1, L z; -1, L x; 1, L y) → N(-1; -1, L y) → False) ∧
    (N(0; 1, L z) → S(0; -1, L x; 1, L y) → N(-1; -1, L y) → False) := by
  rcases y.eq_zero_or_pos with rfl | hy
  · rows <;> linarith [L_zero]
  rcases lt_or_ge x y with k | k
  · rows <;> linarith [strictMono_L k, L_floor z]
  have hz : 0 < z := by rw [h]; exact Nat.div_pos k hy
  have k : x ≤ 2 * (z * y) := by
    have := Nat.div_add_mod x y
    rw [← h, Nat.mul_comm] at this
    have := Nat.mod_lt x hy
    have : y ≤ z * y := Nat.le_mul_of_pos_left y hz
    omega
  have := L_double (z * y)
  rw [L_mul hz hy] at this
  rows <;> linarith [L_nonneg hz, L_le k]

theorem L_div_exact (x y z : ℕ) (h : z = x / y) (bx : Binary x) (by' : Binary y) :
    N(0; 1, L z; -1, L x; 1, L y) → N(-1; -1, L y) → False := by
  subst z
  rcases by' with rfl | ⟨n, rfl⟩
  · rows; linarith [L_zero]
  rcases bx with rfl | ⟨m, rfl⟩
  · rw [Nat.zero_div]; rows
    linarith [L_nonneg (show 0 < 2 ^ n by positivity)]
  rcases lt_or_ge m n with k | k
  · rows
    have k' : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n from k)
    linarith [L_floor (2 ^ m / 2 ^ n), L_two_pow m, L_two_pow n]
  rw [Nat.pow_div k (by decide)]; rows
  linarith [L_two_pow (m - n), L_two_pow m, L_two_pow n, Nat.cast_sub (R := ℝ) k]

theorem V_clog_up (x z : ℕ) (h : z = Nat.clog 2 x) :
    S(1; -1, V z; 1, L x) → N(0; -1, V z) → False := by
  rcases z with _ | n
  · rows; linarith [Nat.cast_zero (R := ℝ)]
  have : 2 ^ n < x := by
    rw [← not_le, ← Nat.clog_le_iff_le_pow (by decide)]
    omega
  rows
  linarith [strictMono_L this, L_two_pow n, Nat.cast_succ (R := ℝ) n]

theorem V_clog_lo (x z : ℕ) (h : z = Nat.clog 2 x) :
    N(0; 1, V z; -1, L x) → False := by
  have : x ≤ 2 ^ z := by rw [h]; exact Nat.le_pow_clog (by decide) _
  rows; linarith [L_le this, L_two_pow z]

end Laws
end Oom
end OAI.NumberTheory.HeckeWeil.Flats
