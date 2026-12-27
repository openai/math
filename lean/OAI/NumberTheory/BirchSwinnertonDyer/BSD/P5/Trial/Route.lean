module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Acceleration

/-!
# Tracking shifts, work and errors along a route of cutoff drops
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

theorem two_le_ratio (k) : 2 ≤ ratio k := by
  rw [ratio, pow_succ]
  exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))

theorem ratio_pos (k) : 0 < ratio k := lt_of_lt_of_le (by norm_num) (two_le_ratio k)

namespace Motor
variable (P : Motor) {s : Step}

theorem shift_pos (ha : 0 < s.a) : 0 < P.shift s :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (P.one_le_D _))) ha

theorem h_pos (ha : 0 < s.a) : 0 < P.h s :=
  mul_pos (zero_lt_one.trans_le (P.one_le_H _)) ha

theorem G_pos : 0 < P.G := mul_pos (by norm_num) (zero_lt_one.trans_le (P.one_le_D _))

theorem β_pos : 0 < P.β := zero_lt_one.trans_le P.one_le_β

/-- Parameters safely covered by size `v` and width ratio `B`. -/
structure Safe (v B : ℝ) (k : ℕ) : Prop where
  threshold : P.threshold k ≤ v
  m : (P.m k : ℝ) ≤ exp v
  d : (P.d k : ℝ) ≤ exp v
  inner : (1 + 32 * P.D k) * ratio k ≤ B
  outer : (1 + P.H k) * ratio k ≤ B

variable {P}

theorem Safe.mono {v B v' : ℝ} {k : ℕ} (h : P.Safe v B k) (hv : v ≤ v') :
    P.Safe v' B k :=
  { h with
    threshold := h.threshold.trans hv
    m := h.m.trans (exp_le_exp.mpr hv)
    d := h.d.trans (exp_le_exp.mpr hv) }

end Motor

/-- Sequence of cutoff drops. Used up through a given length. -/
structure Route where
  step : ℕ → Step
  pos (i) : 0 < (step i).a
  link (i) : (step i).next = (step (i + 1)).a

namespace Route
variable (r : Route)

abbrev a (i : ℕ) := (r.step i).a
abbrev k (i : ℕ) := (r.step i).k

def tail : Route where
  step i := r.step (i + 1)
  pos _ := r.pos _
  link _ := r.link _

theorem apos (i : ℕ) : 0 < r.a i := r.pos i
theorem next_tail : (r.step 0).next = r.tail.a 0 := r.link 0

theorem eq_ratio_mul (i : ℕ) : r.a i = ratio (r.k i) * r.a (i + 1) := by
  unfold k a
  rw [← r.link i, Step.next, mul_div_cancel₀ _ (ratio_pos _).ne']

theorem twice (i : ℕ) : 2 * r.a (i + 1) ≤ r.a i :=
  (mul_le_mul_of_nonneg_right (two_le_ratio _) (r.pos (i + 1)).le).trans_eq (r.eq_ratio_mul i).symm

theorem anti : Antitone r.a := antitone_nat_of_succ_le fun i =>
  (le_mul_of_one_le_left (r.pos _).le (by norm_num : (1:ℝ) ≤ 2)).trans (r.twice i)

theorem le_start (i : ℕ) : r.a i ≤ r.a 0 := r.anti (Nat.zero_le i)

variable (P : Motor)

def total (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, P.shift (r.step i)
def totalH (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, P.h (r.step i)
def weight (n : ℕ) : ℕ := P.weight r.step n
def weightH (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, P.d (r.k i)

theorem total_nonneg (n) : 0 ≤ r.total P n :=
  Finset.sum_nonneg fun i _ => (P.shift_pos (r.pos i)).le

theorem totalH_nonneg (n) : 0 ≤ r.totalH P n :=
  Finset.sum_nonneg fun i _ => (P.h_pos (r.pos i)).le

theorem total_succ (n) : r.total P (n + 1) = r.tail.total P n + P.shift (r.step 0) :=
  Finset.sum_range_succ' _ _

theorem totalH_succ (n) : r.totalH P (n + 1) = r.tail.totalH P n + P.h (r.step 0) :=
  Finset.sum_range_succ' _ _

theorem weightH_succ (n) : r.weightH P (n + 1) = r.tail.weightH P n * P.d (r.k 0) :=
  Finset.prod_range_succ' _ _

/-- Restrictions for the loops up to length `n`. -/
structure Fits (v B : ℝ) (n : ℕ) : Prop where
  start : r.a 0 ≤ exp v
  last : (r.a n)⁻¹ ≤ exp v
  safe : ∀ i, i < n → P.Safe v B (r.k i)

namespace Fits
variable {r P} {v B : ℝ} {n i : ℕ}

theorem upper (h : r.Fits P v B n) (i) : r.a i ≤ exp v :=
  (r.le_start i).trans h.start

theorem lower (h : r.Fits P v B n) (hi : i ≤ n) : (r.a i)⁻¹ ≤ exp v :=
  (inv_anti₀ (r.apos n) (r.anti hi)).trans h.last

theorem first (h : r.Fits P v B n) : (r.a 0)⁻¹ ≤ exp v := h.lower n.zero_le

theorem step (h : r.Fits P v B n) (i) (hi : i < n) :
    P.Fits v (r.step i) :=
  ⟨r.pos i, h.upper i, h.lower hi.le, (h.safe i hi).threshold⟩

theorem tail (h : r.Fits P v B (n + 1)) : r.tail.Fits P v B n :=
  ⟨h.upper 1, h.last, fun i hi => h.safe (i + 1) (by omega)⟩

theorem mono (h : r.Fits P v B n) {v'} (hv : v ≤ v') : r.Fits P v' B n :=
  ⟨h.start.trans (exp_le_exp.mpr hv), h.last.trans (exp_le_exp.mpr hv),
    fun i hi => (h.safe i hi).mono hv⟩

theorem width_inner (h : r.Fits P v B (n + 1)) :
    r.a 0 + P.shift (r.step 0) ≤ B * r.tail.a 0 := by
  calc
    _ = (1 + 32 * P.D (r.k 0)) * r.a 0 := by rw [add_mul, one_mul]; rfl
    _ = ((1 + 32 * P.D (r.k 0)) * ratio (r.k 0)) * r.a 1 := by rw [r.eq_ratio_mul 0, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.safe 0 (by omega)).inner (r.apos 1).le

theorem width_outer (h : r.Fits P v B (n + 1)) :
    r.a 0 + P.h (r.step 0) ≤ B * r.tail.a 0 := by
  calc
    _ = (1 + P.H (r.k 0)) * r.a 0 := by rw [add_mul, one_mul]; rfl
    _ = ((1 + P.H (r.k 0)) * ratio (r.k 0)) * r.a 1 := by rw [r.eq_ratio_mul 0, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.safe 0 (by omega)).outer (r.apos 1).le

private theorem prod_bound {g : ℕ → ℕ} (h : ∀ i < n, g i ≤ exp v) :
    ((∏ i ∈ Finset.range n, g i : ℕ) : ℝ) ≤ exp (n * v) := by
  rw [Nat.cast_prod, exp_nat_mul]
  apply le_trans (b := ∏ _i ∈ Finset.range n, exp v)
  · exact Finset.prod_le_prod₀ (by intros; positivity) (fun i hi => h i (Finset.mem_range.mp hi))
  · simp

theorem weight (h : r.Fits P v B n) : r.weight P n ≤ exp (n * v) :=
  prod_bound fun i hi => (h.safe i hi).m

theorem weightH (h : r.Fits P v B n) : r.weightH P n ≤ exp (n * v) :=
  prod_bound fun i hi => (h.safe i hi).d

end Fits
end Route
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
