module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance.Window

/-!
# Truncate the two tails

Discard high powers k > K, and far antidiagonals outside |log n − t| ≤ 4aℓ:
the Weil estimate combined with the sloping roof controls high k on the band,
and outside the band use additionally its steep cutoff. The narrower band
has the advantage that now distinct remaining prime powers are coprime.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
open Finset Real Filter Topology
set_option autoImplicit false

open Moment

variable {a b ℓ : ℝ}
def close (a ℓ : ℝ) (n : ℕ) : Prop := |log n - t ℓ| ≤ 4*a*ℓ

def low (a : ℝ) (n : ℕ) : Prop := ∃ p k : ℕ, p.Prime ∧ p^k = n ∧ 16*a*k ≤ 1

open scoped Classical
def kept (a ℓ : ℝ) : Finset ℕ := {n ∈ terms ℓ | close a ℓ n ∧ low a n}

lemma mem {n} : n ∈ kept a ℓ ↔ n ∈ terms ℓ ∧ close a ℓ n ∧ low a n := mem_filter

lemma sub : kept a ℓ ⊆ terms ℓ := fun _ hn => (mem.mp hn).1

namespace Room
variable (H : Room a b ℓ)
include H

lemma core {n} (hn : close a ℓ n) : log n ∈ Set.Icc (5*ℓ) (7*ℓ) := by
  rw [close,t,abs_le] at hn
  constructor <;> linarith [mul_le_mul_of_nonneg_right H.a_le H.pos.le, H.high]

omit H in
lemma half {p : ℕ} (hp : p.Prime) : 1/2 ≤ log p := by
  have pos : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  exact le_trans (by linarith) (log_le_log (by norm_num) pos)

lemma unique {p i j : ℕ} (hp : p.Prime)
    (hi : close a ℓ (p^i)) (hj : close a ℓ (p^j)) (h : 16*a*i ≤ 1) : i = j := by
  have e := (H.core hi).1
  rw [Nat.cast_pow, log_pow] at e
  have big : 8*a*ℓ < log p := by
    linarith [H.wide, mul_le_mul_of_nonneg_left e H.a_pos.le,
      mul_le_mul_of_nonneg_right h (show 0 ≤ log p by linarith [half hp])]
  rw [close,Nat.cast_pow,log_pow,abs_le] at hi hj
  have gap : |(i:ℝ)-j| < 1 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ log p by linarith [half hp])
    rw [← abs_of_nonneg (show 0 ≤ log p by linarith [half hp]), ← abs_mul, abs_lt]
    constructor <;> linarith [le_abs_self (log p)]
  have : |(i:ℤ)-j| < 1 := by exact_mod_cast gap
  rw [abs_lt] at this
  omega

lemma cop : Set.Pairwise (kept a ℓ : Set ℕ) Nat.Coprime := by
  intro m hm n hn hmn
  obtain ⟨_,cm,p,i,hp,rfl,hi⟩ := mem.mp hm
  obtain ⟨_,cn,q,j,hq,rfl,_⟩ := mem.mp hn

  apply Nat.Coprime.pow
  apply (Nat.coprime_primes hp hq).mpr
  rintro rfl
  exact hmn (by rw [H.unique hp cm cn hi])

omit H in
lemma count (x) : #(Icc 1 ⌊exp x⌋₊) ≤ exp x := by
  simpa using Nat.floor_le (exp_pos x).le

lemma cost_high {s : Finset ℕ} (hs : ∀ n ∈ s, close a ℓ n ∧ ¬ low a n ∧ IsPrimePow n) :
    s.card ≤ exp (113*a*ℓ) := by
  let A := Icc 1 ⌊exp (112*a*ℓ)⌋₊
  let B := Icc 1 ⌊exp (a*ℓ)⌋₊
  have est : (A ×ˢ B).card ≤ exp (113*a*ℓ) := by
    rw [card_product,Nat.cast_mul,show 113*a*ℓ=112*a*ℓ+a*ℓ by ring, exp_add]
    exact mul_le_mul (count _) (count _) (by positivity) (exp_pos _).le
  refine le_trans (Nat.cast_le.mpr ?_) est
  apply card_le_card_of_surjOn (fun i => i.1 ^ i.2)
  intro n hn
  obtain ⟨cl,hi,p,k,hp',hk,rfl⟩ := hs n hn
  have hp := Nat.prime_iff.mpr hp'
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have e := (H.core cl).2
  rw [Nat.cast_pow,log_pow] at e
  have high : 1 ≤ 16*a*k :=
    (not_le.mp (fun h => hi ⟨p,k,hp,rfl,h⟩)).le

  have base : log p ≤ 112*a*ℓ := by
    linarith [mul_le_mul_of_nonneg_right high (show 0 ≤ log p by linarith [half hp]),
      mul_le_mul_of_nonneg_left e H.a_pos.le]
  have range : k ≤ 16*ℓ := by
    linarith [mul_le_mul_of_nonneg_left (half hp) (Nat.cast_nonneg (α:=ℝ) k),H.high]
  exact ⟨(p,k), mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_floor ((log_le_iff_le_exp hp0).mp base)⟩,
     mem_Icc.mpr ⟨hk, Nat.le_floor (range.trans H.many)⟩⟩, rfl⟩

end Room

lemma log_nn {n : ℕ} (hn : n ∈ terms ℓ) : 0 ≤ log n :=
  log_nonneg (by exact_mod_cast (mem_Icc.mp hn).1)

variable {c : ℕ → ℂ} {w : ℝ → ℝ}

namespace Solution
variable (H : Solution a b ℓ c w)
include H

/-- Energy cost, including the two possible extra cutoffs. -/
lemma envelope (x) {n} (hn : n ∈ terms ℓ) :
    charge (t ℓ) c (root w) x n ≤
      exp (2*a*ℓ - 100*a*log n - (100/a)*(cut a ℓ x + cut a ℓ (log n - t ℓ - x))) := by
  rw [H.value]
  calc
    _ ≤ exp (a*ℓ - log n / 2)^2 * exp (roof a b ℓ x) *
          exp (roof a b ℓ (log n - t ℓ - x)) :=
      mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (H.small n hn) _)
          (H.cap x) (H.fix.pos _).le (sq_nonneg _))
        (H.cap _) (H.fix.pos _).le (by positivity)
    _ ≤ _ := by
      rw [pow_two, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      unfold roof
      linarith [mul_le_mul_of_nonneg_right H.limit (log_nn hn)]

lemma band_cost (x) {n} (hn : n ∈ terms ℓ) (cl : close a ℓ n) :
    charge (t ℓ) c (root w) x n ≤ exp (-498*a*ℓ) := by
  refine (H.envelope x hn).trans (exp_monotone ?_)
  refine (sub_le_self _ (mul_nonneg (by linarith [H.toRoom.steep])
    (add_nonneg (le_max_right _ _) (le_max_right _ _)))).trans ?_
  linarith [mul_le_mul_of_nonneg_left (H.toRoom.core cl).1 H.a_pos.le]

lemma outside_cost (x) {n} (hn : n ∈ terms ℓ) (h : ¬ close a ℓ n) :
    charge (t ℓ) c (root w) x n ≤ exp (-100*ℓ) := by
  refine (H.envelope x hn).trans (exp_monotone ?_)
  let y := log n - t ℓ - x
  have r : 4*a*ℓ ≤ |x| + |y| :=
    le_trans (by rw [show x+y=log n - t ℓ by unfold y; ring]; exact (not_le.mp h).le)
      (abs_add_le x y)
  have cst : 200*ℓ ≤ (100/a) * (cut a ℓ x + cut a ℓ y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ H.a_pos]
    unfold cut
    linarith [le_max_left (|x|-a*ℓ) 0, le_max_left (|y|-a*ℓ) 0]
  unfold y at cst
  linarith [mul_nonneg H.a_pos.le (log_nn hn), H.high,
    mul_le_mul_of_nonneg_right H.toRoom.a_le H.toRoom.pos.le]

lemma discarded (x) :
    ∑ n ∈ terms ℓ \ kept a ℓ, charge (t ℓ) c (root w) x n ≤ exp (-(a*ℓ)) := by
  let s := terms ℓ \ kept a ℓ
  let M := s.filter (fun n => close a ℓ n ∧ IsPrimePow n)
  have ms : M ⊆ s := filter_subset _ _
  have ts : s ⊆ terms ℓ := sdiff_subset
  have mm {n} (hn : n ∈ M) := (mem_filter.mp hn).2
  have card : M.card ≤ exp (113*a*ℓ) := by
    apply H.toRoom.cost_high
    intro n hn
    exact ⟨(mm hn).1,fun lo => (mem_sdiff.mp (ms hn)).2
      (mem.mpr ⟨ts (ms hn),(mm hn).1,lo⟩), (mm hn).2⟩
  have c' : (s \ M).card ≤ exp (8*ℓ) :=
    (Nat.cast_le.mpr (card_le_card (sdiff_subset.trans ts))).trans (Room.count _)
  have one {n} (hn : n ∈ s \ M) : charge (t ℓ) c (root w) x n ≤ exp (-100*ℓ) := by
    obtain ⟨hs,no⟩ := mem_sdiff.mp hn
    by_cases cl : close a ℓ n
    · have := H.vanish n (fun hp => no (mem_filter.mpr ⟨hs,cl,hp⟩))
      simp [charge,this,exp_nonneg]
    exact H.outside_cost x (ts hs) cl
  rw [← sum_sdiff ms]
  refine (add_le_add (sum_le_sum (fun _ hn => one hn)) (sum_le_sum (fun n hn =>
    H.band_cost x (ts (ms hn)) (mm hn).1))).trans ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right c' (exp_pos _).le)
    (mul_le_mul_of_nonneg_right card (exp_pos _).le)).trans ?_
  rw [← exp_add, ← exp_add]
  calc
    _ ≤ exp (-(a*ℓ)-1) + exp (-(a*ℓ)-1) := by
      gcongr <;> linarith [H.wide,H.high,
        mul_le_mul_of_nonneg_right H.toRoom.a_le H.toRoom.pos.le]
    _ ≤ _ := by
      rw [← two_mul,exp_sub,← mul_div_assoc,div_le_iff₀' (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le

public lemma pays {R : ℝ} (hR : exp (100*ℓ) ≤ R) : ∃ s, Pays a R ℓ (t ℓ) c (root w) s := by
  refine ⟨kept a ℓ, ?_, H.positive, H.bound, H.near hR, sub, H.toRoom.cop, ?_,
    fun x => H.upper x sub, H.discarded, ?_⟩
  · intro n hn
    refine (H.small n hn).trans (exp_monotone ?_)
    linarith [log_nn hn, H.high, mul_le_mul_of_nonneg_right H.toRoom.a_le H.toRoom.pos.le]
  · intro n hn
    exact le_trans (mem.mp hn).2.1
      (by linarith [mul_le_mul_of_nonneg_right H.toRoom.a_le H.toRoom.pos.le,H.high])
  · intro x hx
    have err : exp (-(a*ℓ)) ≤ 1/4 := by
      rw [exp_neg, ← one_div]
      gcongr
      linarith [H.wide,add_one_le_exp (a*ℓ)]
    have i := H.interior hx
    rw [← sum_sdiff (show kept a ℓ ⊆ terms ℓ from sub)] at i
    linarith [H.discarded x]

end Solution
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Balance
