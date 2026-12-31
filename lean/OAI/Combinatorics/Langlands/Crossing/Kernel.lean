module

public import OAI.Combinatorics.Langlands.Crossing.Wick
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Divided-derivative contraction

The contraction for a pair (p,q) is the product
`(-1)^p binom(p+q,p) z^p / (z-1)^(p+q+1)`. We verify the
coefficient form needed in `wick`, using Pascal's rule.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands.Crossing

open Finset Filter

/-- Binomial-weighted sum. -/
def ws (k : ℕ) (a : ℕ → ℤ) : ℤ := ∑ᶠ n, (n.choose k : ℤ) * a n

theorem ws_finite {a : ℕ → ℤ} {m : ℕ} (h : ∀ n ≥ m, a n = 0) (k : ℕ) :
    ws k a = ∑ n ∈ range m, (n.choose k : ℤ) * a n := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro n hn
  simp only [mem_coe, mem_range]
  by_contra! hnm
  exact hn (by simp [h n hnm])

theorem ws_drop {m k : ℕ} (h : m ≤ k) (a : ℕ → ℤ) :
    ws k a = ∑ᶠ d, ((d+m).choose k : ℤ) * a (d+m) := by
  calc
    _ = ∑ᶠ n ∈ Set.range (· + m), (n.choose k : ℤ) * a n := by
      rw [ws, finsum_mem_def]
      refine finsum_congr (fun n => ?_)
      by_cases hn : m ≤ n
      · have he : n ∈ Set.range (· + m) := ⟨n-m, Nat.sub_add_cancel hn⟩
        simp [he]
      · simp [Nat.choose_eq_zero_of_lt (show n < k by omega), Set.indicator]
    _ = _ := finsum_mem_range (by intro d d' h; exact Nat.add_right_cancel h)

theorem ws_jump {a : ℕ → ℤ} (h : ∀ᶠ n in atTop, a n = 0) :
    ws 0 a - ws 0 (fun n => a (n+1)) = a 0 ∧
      ∀ k : ℕ, ws (k+1) a - ws (k+1) (fun n => a (n+1)) = ws k (fun n => a (n+1)) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  have ha : ∀ n ≥ m+1, a n = 0 := fun n hn => hm n (by omega)
  have hb : ∀ n ≥ m, (fun i => a (i+1)) n = 0 := fun n hn => hm _ (by omega)
  simp only [ws_finite ha, ws_finite hb]
  constructor
  · rw [sum_range_succ']; simp
  · intro k
    rw [sum_range_succ', Nat.choose, Nat.cast_zero, zero_mul, add_zero,
      ← sum_sub_distrib]
    refine sum_congr rfl (fun n _ => ?_)
    rw [Nat.choose_succ_succ, Nat.cast_add]; ring

/-- Multiply by (z−1)^−(k+1) on both sides. -/
def unpole (k : ℕ) (u : Duo) : Duo
  | false, s => ws k (fun n => u false (s+n+1))
  | true, s => alt (k+1) * ws k (fun n => u true (s+k-n))

theorem unpole_step {u : Duo} (hi : ∀ᶠ n in atTop, u false n = 0)
    (lo : ∀ᶠ n in atBot, u true n = 0) (i : Bool) (s : ℤ) :
    diff 1 (unpole 0 u i) s = u i s ∧
      ∀ k, diff 1 (unpole (k+1) u i) s = unpole k u i s := by
  cases i
  · simp only [diff_one, unpole, show ∀ n : ℕ, s-1+n+1=s+n by intros; omega]
    have h : ∀ᶠ n in atTop, (fun n : ℕ => u false (s+n)) n = 0 := by
      obtain ⟨m,hm⟩ := eventually_atTop.mp hi
      filter_upwards [eventually_ge_atTop (m-s).toNat] with n hn using hm _ (by omega)
    simpa [← add_assoc] using ws_jump h
  · simp only [diff_one, unpole]
    have h (k : ℕ) : ∀ᶠ n in atTop, (fun n : ℕ => u true (s+k-n)) n = 0 := by
      obtain ⟨m,hm⟩ := eventually_atBot.mp lo
      filter_upwards [eventually_ge_atTop (s+k-m).toNat] with n hn using hm _ (by omega)
    have ar (k n : ℕ) : s+k-((n+1:ℕ):ℤ) = s-1+k-n := by omega
    constructor
    · have e := (ws_jump (h 0)).1
      simp only [ar] at e
      simp only [Nat.cast_zero, add_zero, sub_zero] at e ⊢
      rw [← e, alt_succ, alt_zero]; ring
    · intro k
      have e := (ws_jump (h (k+1))).2 k
      simp only [ar] at e
      rw [alt_succ, ← mul_sub, neg_mul, ← mul_neg, neg_sub, e,
        show s-1+((k+1:ℕ):ℤ) = s+k by omega]

theorem unpole_regular {u : Duo} (hi : ∀ᶠ n in atTop, u false n = 0)
    (lo : ∀ᶠ n in atBot, u true n = 0) {j c} (reg : Regular u j c) (k : ℕ) :
    Regular (unpole k u) (j+(k+1)) c := by
  refine reg.of_diff_eq (fun i => ?_)
  rw [diff_add]
  congr 1
  induction k with
  | zero => exact funext (fun s => (unpole_step hi lo i s).1)
  | succ k ih =>
    rw [diff_add, funext (fun s => (unpole_step hi lo i s).2 k)]
    exact ih

/-- Coefficients for divided derivatives. -/
def cf (p d : ℕ) : ℤ := d.choose p

def cg (p d : ℕ) : ℤ := alt p * (d+p).choose p

/-- Contraction coefficient. -/
def cc (p q : ℕ) : ℤ := alt p * (p+q).choose p

theorem cg_cf (p q d : ℕ) :
    cg p d * cf q d = cc p q * ((d+p).choose (p+q) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (Nat.choose_mul (n := d+p) (show p ≤ p+q by omega))
  rw [show d+p-p=d by omega, show p+q-p=q by omega, Nat.cast_mul, Nat.cast_mul] at h
  unfold cg cf cc
  rw [mul_assoc, ← h]; ring

theorem cc_swap (p q : ℕ) : cc p q * alt (p+q+1) = -cc q p := by
  simp only [cc, alt_succ, alt_add]
  rw [Nat.choose_symm_of_eq_add (a := p) (b := q) rfl, add_comm q p]
  calc
    _ = -((alt p)^2 * (alt q * ↑((p+q).choose q))) := by ring
    _ = _ := by rw [alt_sq, one_mul]

theorem kern_cf (p q : ℕ) (u : Duo) :
    kern cf cg p q u = cc p q • move p (unpole (p+q) u) := by
  funext i s
  cases i
  · simp only [kern, Pi.smul_apply, smul_eq_mul, move, shift_apply, unpole]
    rw [ws_drop (show p ≤ p+q by omega), mul_finsum]
    refine finsum_congr (fun d => ?_)
    rw [cg_cf, show s-p+((d+p:ℕ):ℤ) = s+d by omega, mul_assoc]
  · simp only [kern, Pi.smul_apply, smul_eq_mul, move, shift_apply, unpole]
    rw [ws_drop (show q ≤ p+q by omega), ← mul_assoc, cc_swap, mul_finsum]
    refine finsum_congr (fun d => ?_)
    rw [mul_comm (cf p d), cg_cf, add_comm q p,
      show s-p+((p+q:ℕ):ℤ)-((d+q:ℕ):ℤ) = s-d by omega, ← neg_mul, mul_assoc]

theorem kern_regular (p q : ℕ) {u : Duo} (hi : ∀ᶠ n in atTop, u false n = 0)
    (lo : ∀ᶠ n in atBot, u true n = 0) {j c} (reg : Regular u j c) :
    Regular (kern cf cg p q u) (j+(p+q+1)) (cc p q * c) := by
  rw [kern_cf]
  exact ((unpole_regular hi lo reg _).moved _).smul _

end OAI.Combinatorics.Langlands.Crossing
