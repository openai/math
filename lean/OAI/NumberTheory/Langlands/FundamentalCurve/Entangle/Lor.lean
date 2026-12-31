module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Lorentz quadratic form for rectangular charges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

/-- Coordinates are a pair (s,t) and an array h. -/
abbrev Lor (ι : Type*) := ℝ × ℝ × (ι → ℝ)

namespace Lor

variable {ι : Type*} [Fintype ι]

def pair (u v : Lor ι) : ℝ :=
  u.1 * v.2.1 + u.2.1 * v.1 - 2 * ∑ i, u.2.2 i * v.2.2 i

def Q (u : Lor ι) : ℝ := pair u u / 2

def Causal (u : Lor ι) : Prop := 0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ Q u

def Timelike (u : Lor ι) : Prop := Causal u ∧ 0 < Q u

variable (u v w : Lor ι)

lemma sym : pair u v = pair v u := by simp [pair, mul_comm, add_comm]

lemma Q_eq : Q u = u.1 * u.2.1 - ∑ i, u.2.2 i ^ 2 := by
  simp only [Q, pair, sq]
  ring

@[simp] lemma pair_zero : pair u 0 = 0 := by simp [pair]

@[simp] lemma zero_pair : pair 0 u = 0 := (sym ..).trans (pair_zero _)

@[simp] lemma pair_add : pair u (v+w) = pair u v + pair u w := by
  simp [pair, mul_add, Finset.sum_add_distrib]; ring

@[simp] lemma add_pair : pair (u+v) w = pair u w + pair v w := by
  rw [sym, pair_add, sym w, sym w]

@[simp] lemma pair_smul (t : ℝ) : pair u (t • v) = t * pair u v := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_left_comm _ t]
  ring

@[simp] lemma smul_pair (t : ℝ) : pair (t • u) v = t * pair u v := by
  rw [sym, pair_smul, sym]

@[simp] lemma pair_sub : pair u (v-w) = pair u v - pair u w := by
  rw [eq_sub_iff_add_eq, ←pair_add, sub_add_cancel]

@[simp] lemma sub_pair : pair (u-v) w = pair u w - pair v w := by
  rw [sym, pair_sub, sym w, sym w]

lemma pair_sum {α} (s : Finset α) (f : α → Lor ι) :
    pair u (∑ i ∈ s, f i) = ∑ i ∈ s, pair u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pair_add, ih]

lemma sum_pair {α} (s : Finset α) (f : α → Lor ι) :
    pair (∑ i ∈ s, f i) u = ∑ i ∈ s, pair (f i) u := by
  rw [sym, pair_sum]
  simp_rw [sym u]

@[simp] lemma Q_zero : Q (0 : Lor ι) = 0 := by simp [Q]

lemma Q_add : Q (u+v) = Q u + Q v + pair u v := by
  simp only [Q, pair_add, add_pair]
  rw [sym v u]; ring

lemma Q_sub : Q (u-v) = Q u + Q v - pair u v := by
  simp only [Q, pair_sub, sub_pair]
  rw [sym v u]; ring

lemma Q_smul (t : ℝ) : Q (t • u) = t^2 * Q u := by simp [Q]; ring

private def time := u.1 + u.2.1

variable {u v w}

private lemma Q_nonpos (h : time u = 0) : Q u ≤ 0 := by
  rw [Q_eq, sub_nonpos]
  unfold time at h
  exact le_trans (by rw [show u.1 = -u.2.1 by linarith]; nlinarith [sq_nonneg u.2.1] : u.1 * u.2.1 ≤ 0) (by positivity)

private lemma Q_nonpos_sub (ht : time u ≠ 0) :
    Q v + (time v / time u)^2 * Q u ≤ (time v / time u) * pair u v := by
  rw [sym, ←pair_smul, ←Q_smul, ←sub_nonpos, ←Q_sub]
  apply Q_nonpos
  convert sub_self (time v) using 1
  have h := div_mul_cancel₀ (time v) ht
  simp [time] at *
  linarith

private lemma Causal.time_pos (hu : Causal u) (hne : u ≠ 0) : 0 < time u := by
  obtain ⟨h1,h2,h3⟩ := hu
  by_contra! h
  unfold time at h
  have h1' : u.1 = 0 := by linarith
  rw [Q_eq,h1',zero_mul,sub_nonneg] at h3
  apply hne
  exact Prod.ext h1' (Prod.ext (by simpa using (show u.2.1 = 0 by linarith)) (funext fun i => by
    have := (Finset.single_le_sum (f := fun i => u.2.2 i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans h3
    simpa using (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))))

lemma Causal.pair_nonneg (hu : Causal u) (hv : Causal v) : 0 ≤ pair u v := by
  by_cases eu : u = 0
  · simp [eu]
  by_cases ev : v = 0
  · simp [ev]
  have ht := hu.time_pos eu
  have hr := div_pos (hv.time_pos ev) ht
  exact nonneg_of_mul_nonneg_right
    ((add_nonneg hv.2.2 (mul_nonneg (sq_nonneg _) hu.2.2)).trans (Q_nonpos_sub ht.ne')) hr

lemma Timelike.ne (hu : Timelike u) : u ≠ 0 := by
  rintro rfl
  simpa using hu.2

lemma Timelike.pair_pos (hu : Timelike u) (hv : Causal v) (ev : v ≠ 0) : 0 < pair u v := by
  have ht := hu.1.time_pos hu.ne
  have hr := div_pos (hv.time_pos ev) ht
  exact pos_of_mul_pos_right
    ((add_pos_of_nonneg_of_pos hv.2.2 (mul_pos (pow_pos hr _) hu.2)).trans_le
      (Q_nonpos_sub ht.ne')) hr.le

lemma Causal.Q_nonpos (hu : Causal u) (eu : u ≠ 0) (h : pair u v = 0) : Q v ≤ 0 := by
  have g := Q_nonpos_sub (v:=v) (hu.time_pos eu).ne'
  rw [h,mul_zero] at g
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hu.2.2)).trans g

@[simp] lemma causal_zero : Causal (0 : Lor ι) := by simp [Causal]

lemma Causal.add (hu : Causal u) (hv : Causal v) : Causal (u+v) :=
  ⟨add_nonneg hu.1 hv.1, add_nonneg hu.2.1 hv.2.1, by
    rw [Q_add]
    exact add_nonneg (add_nonneg hu.2.2 hv.2.2) (hu.pair_nonneg hv)⟩

lemma Timelike.add (hu : Timelike u) (hv : Causal v) : Timelike (u+v) :=
  ⟨hu.1.add hv, by
    rw [Q_add]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hu.2 hv.2.2)
      (hu.1.pair_nonneg hv)⟩

lemma Causal.smul (hu : Causal u) {r : ℝ} (hr : 0 ≤ r) : Causal (r • u) :=
  ⟨mul_nonneg hr hu.1, mul_nonneg hr hu.2.1, by
    rw [Q_smul]; exact mul_nonneg (sq_nonneg _) hu.2.2⟩

lemma Timelike.smul (hu : Timelike u) {r : ℝ} (hr : 0 < r) : Timelike (r • u) :=
  ⟨hu.1.smul hr.le, by rw [Q_smul]; exact mul_pos (pow_pos hr _) hu.2⟩

lemma Timelike.first (hu : Timelike u) : 0 < u.1 := by
  have h := hu.2
  rw [Q_eq, sub_pos] at h
  exact pos_of_mul_pos_left ((by positivity : 0 ≤ ∑ i, u.2.2 i ^ 2).trans_lt h) hu.1.2.1

lemma Q_axial (s t : ℝ) : Q ((s,t,0) : Lor ι) = s*t := by simp [Q_eq]

lemma causal_axial {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Causal ((s,t,0) : Lor ι) := ⟨hs,ht, by rw [Q_axial]; exact mul_nonneg hs ht⟩

lemma timelike_axial {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Timelike ((s,t,0) : Lor ι) :=
  ⟨causal_axial hs.le ht.le, by rw [Q_axial]; exact mul_pos hs ht⟩

/-- Split a causal charge into two null ones, one axial. -/
lemma Causal.split (hu : Causal u) :
    ∃ v w, Causal v ∧ Q v = 0 ∧ Causal w ∧ Q w = 0 ∧ v + w = u := by
  rcases hu.2.2.eq_or_lt with h | h
  · exact ⟨u,0,hu,h.symm,causal_zero,Q_zero,add_zero _⟩
  have h1 := Timelike.first ⟨hu,h⟩
  let r := Q u / u.1
  let w : Lor ι := (0,r,0)
  have hr : r*u.1 = Q u := div_mul_cancel₀ _ h1.ne'
  have hw : Q w = 0 := (Q_axial 0 r).trans (zero_mul _)
  have hv : Q (u-w) = 0 := by
    rw [Q_sub,hw]
    simp [w,pair]
    linarith
  refine ⟨u-w,w,⟨?_,?_,hv.ge⟩,hv, causal_axial le_rfl (div_pos h h1).le, hw,
    sub_add_cancel _ _⟩
  · simpa [w] using h1.le
  · change 0 ≤ u.2.1 - r
    rw [sub_nonneg]
    apply (div_le_iff₀ h1).mpr
    rw [Q_eq,mul_comm]
    exact sub_le_self _ (by positivity)
