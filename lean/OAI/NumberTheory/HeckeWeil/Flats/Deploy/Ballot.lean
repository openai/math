module

public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Pack

/-!
# Multiplicative-weights sweep with sparse online-state checking

Given keys, split jobs in two; `posted` unique correct transcript of
the bit choices; `post_gates` can check it; `discrepancy` load bound.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Scale.Theater

open Script Seg

variable {c : Scale} {n : ℕ}

namespace Ballot

-- Table of weights per row and column. Job visits one column
-- per input position (`Size`), updating both corresponding rows there.
@[oom_inline] abbrev Row (c : Scale) := c.Size × Bool
@[oom_inline] abbrev Column (c : Scale) := Option (Tick c × c.Page)
@[oom_inline] abbrev Keys (c : Scale) (n : ℕ) := c.Size → Fin n → Column c
@[oom_hint] def ceiling (c : Scale) := 2 ^ (10 * c.h)
@[oom_inline] abbrev Weight (c : Scale) := Fin (ceiling c + 1)

def one (c : Scale) : Weight c := ⟨1, by oom⟩

/-- Multiply by 1 ± 1/h and bias upward; will also cap. -/
@[wire_rule, oom_hint] def accrue (b : Bool) (w : Weight c) :=
  if b then w.val + w.val / c.h + 1 else (w.val - w.val / c.h) + 1

def step (q : Bool × Weight c) : Weight c :=
  ⟨min (ceiling c) (accrue q.1 q.2), Nat.lt_succ_of_le (min_le_left ..)⟩

@[wire_rule] lemma step_gates : Gates (step (c := c)) (c.h ^ 8) := by
  unfold step; wire; oom

def score (now : Row c → Weight c) (b : Bool) :=
  ∑ r, (step (decide (b = r.2), now r)).val

/-- Choose bit minimizing total weight after update (`now`: at touched cells). -/
def vote (now : Row c → Weight c) := decide (score now true < score now false)

@[wire_rule] lemma vote_gates : Gates (vote (c := c)) (c.h ^ 12) := by
  unfold vote score; wire; oom

lemma cheap (now : Row c → Weight c) :
    score now (vote now) ≤ ∑ r, ((now r).val + 1) := by
  have h : score now true + score now false ≤ 2 * ∑ r, ((now r).val + 1) := by
    unfold score; rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro r _
    simp only [step]
    refine (Nat.add_le_add (min_le_right ..) (min_le_right ..)).trans ?_
    have := Nat.div_le_self (now r).val c.h
    cases r.2 <;> simp [accrue] <;> omega
  by_cases t : score now true < score now false <;> simp [vote, t] <;> omega

variable (k : Keys c n)

@[wire_rule] def report (x : Bits n) (r : Row c) (j : Fin n) :=
  (k r.1 j, decide (x j = r.2))

/-- Given bits, output correct next bit after every proper prefix. -/
def post (x : Bits n) : Bits n :=
  let current := fun r => scan (one c) step (report k x r)
  fun j => vote (fun r => current r j)

lemma post_gates (hn : n ≤ c.taskCost) :
    Gates (fun q : Keys c n × Bits n => post q.1 q.2) (c.E / c.J ^ 8) := by
  unfold post; wire; oom

/-- Cell (`r`, column) weight history. -/
def meter (x : Bits n) (r : Row c) :=
  states (one c) step (report k x r)

def now (x : Bits n) (j : Fin n) (r : Row c) :=
  meter k x r (k r.1 j) j.castSucc

lemma post_congr (x y : Bits n) (j : Fin n) (h : ∀ i < j, x i = y i) :
    post k x j = post k y j := by
  change vote (now k x j) = vote (now k y j)
  congr 1; funext r
  suffices ∀ i : Fin (n + 1), i.val ≤ j.val →
      meter k x r (k r.1 j) i = meter k y r (k r.1 j) i from this _ le_rfl
  intro i
  unfold meter
  induction i using Fin.induction with
  | zero => intro; rfl
  | succ i ih =>
    intro hle
    have l : i < j := hle
    rw [states_step, states_step, ih l.le,
      show report k x r i = report k y r i by simp [report, h i l]]

/-- Uniqueness by causality. -/
lemma posted : ∃! x, x = post k x := by
  let x := wellFounded_lt.fix (C := fun _ => Bool) (fun j f =>
    post k (fun i => if h : i < j then f i h else false) j)
  have e : x = post k x := by
    funext j; unfold x; rw [WellFounded.fix_eq]
    exact post_congr k _ x j (fun i h => dite_eq_left h)
  refine ⟨x, e, fun y (hy : y = post k y) => ?_⟩
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [hy, e]
    exact post_congr k y x j ih

variable (x : Bits n)

lemma meter_step (r : Row c) (a : Column c) (j : Fin n) :
    meter k x r a j.succ =
      if k r.1 j = a then step (decide (x j = r.2), meter k x r a j.castSucc)
      else meter k x r a j.castSucc := by
  unfold meter; rw [states_step]; simp [report]

lemma row_step (r : Row c) (j : Fin n) :
    (∑ a, (meter k x r a j.succ).val) + (now k x j r).val =
      (∑ a, (meter k x r a j.castSucc).val) +
      (step (decide (x j = r.2), now k x j r)).val := by
  conv_lhs => rw [← sum_erase_add _ _ (mem_univ (k r.1 j))]
  conv_rhs => rw [← sum_erase_add _ _ (mem_univ (k r.1 j))]
  rw [meter_step, ite_eq_left rfl]
  rw [add_right_comm]
  unfold now
  congr 2
  exact sum_congr rfl (fun a ha => by rw [meter_step, ite_eq_right (mem_erase.mp ha).1.symm])

def total (i : Fin (n + 1)) :=
  ∑ r, ∑ a, (meter k x r a i).val

lemma total_le (hp : x = post k x) (i : Fin (n + 1)) :
    total k x i ≤ Fintype.card (Row c) * (Fintype.card (Column c) + i.val) := by
  induction i using Fin.induction with
  | zero => simp [total, meter, states_zero, one]
  | succ j ih =>
    have h : total k x j.succ + (∑ r, (now k x j r).val) =
        total k x j.castSucc + score (now k x j) (x j) := by
      rw [total, total, score, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun r _ => row_step ..)
    rw [show x j = vote (now k x j) from congrFun hp j] at h
    have cst := cheap (now k x j)
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at cst
    rw [Fin.val_succ, ← add_assoc, mul_add _ _ 1, mul_one]
    rw [Fin.val_castSucc] at ih; omega

/-- Thus the cap never binds in a correct transcript. -/
lemma meter_lt (hn : n ≤ c.taskCost) (hp : x = post k x)
    (r : Row c) (a : Column c) (i : Fin (n + 1)) :
    (meter k x r a i).val < ceiling c := by
  have h : (meter k x r a i).val ≤ total k x i :=
    le_trans (single_le_sum (f := fun a => (meter k x r a i).val)
      (by intros; omega) (mem_univ a)) <|
      single_le_sum (f := fun r => ∑ a, (meter k x r a i).val)
        (by intros; omega) (mem_univ r)
  exact (h.trans (total_le k x hp i)).trans_lt (by oom)

lemma meter_pos (r : Row c) (a : Column c) (i : Fin (n + 1)) :
    0 < (meter k x r a i).val := by
  induction i using Fin.induction with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    rw [meter_step]
    split
    · exact lt_min (by oom) (by unfold accrue; split <;> exact Nat.zero_lt_succ _)
    · exact ih

open Real

lemma log_gain {h u v : ℝ} (b : Bool) (big : 2 ≤ h) (pos : 0 < u)
    (inc : u * ((if b then h + 1 else h - 1) / h) ≤ v) :
    (if b then 2 * h else 0) + h ^ 2 * log u ≤ (h + 2) + h ^ 2 * log v := by
  have hh : 0 < h := by linarith
  let z := (if b then h + 1 else h - 1) / h
  have pz : 0 < z := div_pos (by split <;> linarith) hh
  have l := log_le_log (mul_pos pos pz) inc
  rw [log_mul pos.ne' pz.ne'] at l
  have t := log_le_sub_one_of_pos (inv_pos.mpr pz)
  rw [log_inv] at t
  have bound : (if b then 2 * h else 0) - (h + 2) ≤ h ^ 2 * (1 - z⁻¹) := by
    have d : 0 < (if b then h + 1 else h - 1) := by split <;> linarith
    unfold z
    rw [inv_div]
    field_simp
    split <;> linarith
  have hz : log u + (1 - z⁻¹) ≤ log v := by linarith
  linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg h)]

lemma accrued (b : Bool) (w : Weight c) :
    (w.val : ℝ) * ((if b then (c.h : ℝ) + 1 else (c.h : ℝ) - 1) / (c.h : ℝ)) ≤ accrue b w := by
  have hh : 0 < c.h := by oom
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  unfold accrue
  split
  · have hi : (w.val : ℝ) < (↑(w.val / c.h : ℕ) + 1) * (c.h : ℝ) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self (w.val / c.h))
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith
  · have lo : (↑(w.val / c.h : ℕ) : ℝ) * c.h ≤ ↑w.val := by
      exact_mod_cast Nat.div_mul_le_self w.val c.h
    rw [Nat.cast_add, Nat.cast_sub (Nat.div_le_self ..), Nat.cast_one]
    linarith

def visits (s : c.Size) (a : Column c) :=
  ∑ j, if k s j = a then 1 else (0 : ℕ)

def wins (s : c.Size) (b : Bool) (a : Column c) :=
  ∑ j, if k s j = a ∧ x j = b then 1 else (0 : ℕ)

/-- Bound visits matching a bit in terms of all visits. -/
lemma discrepancy (hn : n ≤ c.taskCost) (hp : x = post k x)
    (s : c.Size) (b : Bool) (a : Column c) :
    2 * c.h * wins k x s b a ≤ (c.h + 2) * visits k s a + 10 * c.h ^ 3 := by
  let w := meter k x (s, b) a
  let credit i := (c.h : ℝ) ^ 2 * Real.log (w i).val
  -- Telescope log weight on this one cell; matches push it up.
  have inc (j : Fin n) :
      (2 * (c.h : ℝ)) * (if k s j = a ∧ x j = b then 1 else 0) + credit j.castSucc ≤
      ((c.h : ℝ) + 2) * (if k s j = a then 1 else 0) + credit j.succ := by
    by_cases e : k s j = a
    · have hg : (w j.succ).val = accrue (decide (x j = b)) (w j.castSucc) := by
        have eq : (w j.succ).val = min (ceiling c) (accrue (decide (x j = b)) (w j.castSucc)) := by
          unfold w; rw [meter_step, ite_eq_left e]; rfl
        have : (w j.succ).val < ceiling c := meter_lt k x hn hp ..
        omega
      unfold credit; rw [hg]
      have := log_gain (decide (x j = b)) (by exact_mod_cast (by oom : 2 ≤ c.h))
        (by exact_mod_cast (meter_pos ..)) (accrued _ (w j.castSucc))
      simpa [e] using this
    · unfold credit w; rw [meter_step, ite_eq_right e]
      simp [e]
  have total := sum_le_sum (s := univ) (fun j _ => inc j)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum _ _ ((c.h : ℝ) + 2)] at total
  have cancel := (Fin.sum_univ_castSucc credit).symm.trans (Fin.sum_univ_succ credit)
  have c0 : credit 0 = 0 := by simp [credit, w, meter, states_zero, one]
  rw [c0] at cancel
  have cap : credit (Fin.last n) ≤ 10 * (c.h : ℝ) ^ 3 := by
    have bound : Real.log (w (Fin.last n)).val ≤ Real.log (2 ^ (10 * c.h)) :=
      log_le_log (by exact_mod_cast meter_pos k x (s, b) a (Fin.last n))
        (by exact_mod_cast (meter_lt k x hn hp (s, b) a (Fin.last n)).le)
    rw [log_pow] at bound
    replace bound := bound.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))
    push_cast at bound
    exact (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq (by ring)
  apply (Nat.cast_le (α := ℝ)).mp
  unfold visits wins; push_cast
  linarith only [total, cancel, cap]

end OAI.NumberTheory.HeckeWeil.Flats.Scale.Theater.Ballot
