module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Script checkpoints

A box at round parameters `A,U` controls arc count relative to `A` and
score (energy plus a tail penalty) relative to `A U²`. We use simple
scalar functions of the width array. No graph structure in these tests.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

open Finset

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

def volume (x : ι → ℕ) : ℝ := ∑ i, (x i : ℝ)

def energy (x : ι → ℕ) : ℝ := ∑ i, (x i : ℝ)^2

/-- Excess over threshold `t` (applied to squares). -/
def excess (t z : ℝ) : ℝ := max (z-t) 0

def spill (t : ℝ) (x : ι → ℕ) : ℝ := ∑ i, excess t ((x i : ℝ)^2)

theorem excess_nonneg (t z : ℝ) : 0 ≤ excess t z := le_max_right ..

theorem excess_le_iff {t z a : ℝ} :
    excess t z ≤ a ↔ z ≤ a + t ∧ 0 ≤ a := by
  rw [excess, max_le_iff, sub_le_iff_le_add]

theorem le_excess (t z : ℝ) : z ≤ excess t z + t :=
  (excess_le_iff.mp le_rfl).1

theorem volume_nonneg (x : ι → ℕ) : 0 ≤ volume x := by
  unfold volume; positivity

theorem energy_nonneg (x : ι → ℕ) : 0 ≤ energy x := by
  unfold energy; positivity

theorem spill_nonneg (t : ℝ) (x : ι → ℕ) : 0 ≤ spill t x :=
  sum_nonneg (fun _ _ => excess_nonneg ..)

theorem energy_le (x : ι → ℕ) : energy x ≤ volume x ^ 2 :=
  sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem volume_sq_le (x : ι → ℕ) :
    volume x ^ 2 ≤ (Fintype.card ι : ℝ) * energy x := by
  simpa [volume, energy] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => (x i : ℝ))

theorem volume_le_linear (x : ι → ℕ) (U : ℝ) :
    2 * volume x * U ≤ Fintype.card ι * U^2 + energy x := by
  unfold volume energy
  rw [mul_sum, sum_mul, ← card_univ, ← nsmul_eq_mul, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith [sq_nonneg (U - (x i : ℝ))]

omit [Fintype ι] in
theorem sum_excess_le (s : Finset ι) (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {t : ℝ} (ht : 0 ≤ t)
    {a : ℝ} (ha : 0 ≤ a) (he : ∑ i ∈ s, z i ≤ a+t) :
    ∑ i ∈ s, excess t (z i) ≤ a := by
  by_cases h : ∃ i ∈ s, t ≤ z i
  · obtain ⟨i, hi, hzi⟩ := h
    have h₀ (j) : excess t (z j) ≤ z j :=
      excess_le_iff.mpr ⟨le_add_of_nonneg_right ht, hz j⟩
    have h₁ := single_le_sum (f := fun j => z j - excess t (z j))
      (fun j _ => sub_nonneg.mpr (h₀ j)) hi
    rw [sum_sub_distrib, show excess t (z i) = z i - t from
      max_eq_left (sub_nonneg.mpr hzi)] at h₁
    linarith
  · push Not at h
    refine le_trans (sum_nonpos (fun i hi => ?_)) ha
    exact excess_le_iff.mpr ⟨by simpa using (h i hi).le, le_rfl⟩

/-- If total energy is at most `a+t`, then total excess over
`t` is at most `a`. -/
theorem spill_le {t : ℝ} (ht : 0 ≤ t) (x : ι → ℕ)
    {a : ℝ} (ha : 0 ≤ a) (he : energy x ≤ a+t) :
    spill t x ≤ a :=
  sum_excess_le _ _ (fun _ => sq_nonneg _) ht ha he

theorem energy_le_spill (t : ℝ) (x : ι → ℕ) :
    energy x ≤ spill t x + Fintype.card ι * t := by
  unfold energy spill
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => le_excess ..

/-- Relative scoring functional at unit `U`. -/
def score (T c U : ℝ) (x : ι → ℕ) : ℝ :=
  energy x + c * spill (T * U^2) x

theorem energy_le_score (T : ℝ) {c : ℝ} (hc : 0 ≤ c) (U : ℝ) (x : ι → ℕ) :
    energy x ≤ score T c U x :=
  le_add_of_nonneg_right (mul_nonneg hc (spill_nonneg ..))

theorem score_reindex (T c U : ℝ) (x : ι → ℕ) (x' : ι' → ℕ) (i : ι ≃ ι')
    (h : ∀ j, x j = x' (i j)) :
    score T c U x = score T c U x' := by
  have e (f : ℕ → ℝ) : ∑ j, f (x j) = ∑ j, f (x' j) :=
    Fintype.sum_equiv i _ _ (fun j => congrArg f (h j))
  unfold score energy spill
  rw [e (fun n => (n : ℝ)^2), e (fun n => excess _ ((n : ℝ)^2))]

structure Box where
  a : ℝ
  e : ℝ
  T : ℝ
  c : ℝ
  nonneg : 0 ≤ c

namespace Box

/-- Standard checkpoint. -/
def base : Box := ⟨1,1,1,0,le_rfl⟩

def Good (b : Box) (A U : ℝ) (x : ι → ℕ) : Prop :=
  (Fintype.card ι : ℝ) ≤ b.a * A ∧
  score b.T b.c U x ≤ b.e * A * U^2

variable {b : Box} {A U : ℝ} {x : ι → ℕ}

theorem Good.reindex (hx : b.Good A U x)
    {x' : ι' → ℕ} (i : ι ≃ ι') (h : ∀ j, x j = x' (i j)) :
    b.Good A U x' := by
  rwa [Good, ← score_reindex _ _ _ _ _ i h, ← Fintype.card_congr i]

theorem Good.energy (hx : b.Good A U x) :
    Estimate.energy x ≤ b.e * A * U^2 :=
  (energy_le_score _ b.nonneg _ _).trans hx.2

theorem Good.card (hx : b.Good A U x) (hA : 0 ≤ A)
    {C : ℝ} (hc : b.a ≤ C) : (Fintype.card ι : ℝ) ≤ C * A :=
  hx.1.trans (mul_le_mul_of_nonneg_right hc hA)

theorem Good.volume (hx : b.Good A U x) (hA : 0 ≤ A) (hU : 0 < U)
    {C : ℝ} (ha : b.a ≤ C) (he : b.e ≤ C) :
    Estimate.volume x ≤ C * A * U := by
  have ha' := mul_le_mul_of_nonneg_right (hx.card hA ha) (sq_nonneg U)
  have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hA) (sq_nonneg U)
  apply le_of_mul_le_mul_right _ hU
  linarith [hx.energy, volume_le_linear x U]

theorem base_good :
    base.Good A U x ↔ (Fintype.card ι : ℝ) ≤ A ∧ energy x ≤ A * U^2 := by
  simp [Good, base, score]

theorem good_of_le (hc : (Fintype.card ι : ℝ) ≤ A) (hx : ∀ i, (x i : ℝ) ≤ U) :
    base.Good A U x := by
  rw [base_good]
  refine ⟨hc, le_trans ?_ (mul_le_mul_of_nonneg_right hc (sq_nonneg U))⟩
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hx i) _

theorem Good.volume_base (hx : base.Good A U x) (hA : 0 ≤ A) (hU : 0 < U) :
    Estimate.volume x ≤ A * U := by
  simpa using hx.volume hA hU (C := 1) le_rfl le_rfl

end Box

end OAI.Geometry.Langlands.EF.Shrink.Estimate
