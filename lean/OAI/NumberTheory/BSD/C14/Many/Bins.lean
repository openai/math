module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many
open scoped BigOperators

structure Bins (G : Type*) (d : ℕ) where
  -- full width
  W : ℝ
  n : ℕ
  positive : 0 < W
  nonzero : 0 < n

namespace Bins
variable {G : Type*} {d : ℕ} (b : Bins G d)

instance : NeZero b.n := ⟨b.nonzero.ne'⟩

abbrev Idx := Fin d → Fin b.n
abbrev Ticket := (Fin d → G) × b.Idx

variable [Fintype G]

/-- Depth assigned to each label. -/
def depth := b.W / Fintype.card G

def mesh := b.depth / b.n

def line (k : ℕ) := k * b.mesh
def upper (i : Fin b.n) := b.line (i.val + 1)
def up (j : b.Idx) (a : Fin d) := b.upper (j a)

def height (j : b.Idx) := ∑ a, b.up j a

def score (p : ℝ) (j : b.Idx) := p * ((𝔼 i, b.height i) - b.height j)

def z (p : ℝ) (i : b.Ticket) := b.score p i.2

lemma line_step (k) : b.line (k + 1) = b.line k + b.mesh := by
  simp [line, add_mul]

lemma line_zero : b.line 0 = 0 := by simp [line]

lemma line_end : b.line b.n = b.depth := by
  unfold line mesh
  have hn : (0:ℝ) < b.n := Nat.cast_pos.mpr b.nonzero
  field_simp

lemma center_score (p : ℝ) : (𝔼 j, b.score p j) = 0 := by
  simp only [score, ← Finset.mul_expect, Finset.expect_sub_distrib,
    Fintype.expect_const, sub_self, mul_zero]

lemma center (p : ℝ) : (𝔼 i, b.z p i) = 0 := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp [z, b.center_score]

lemma score_mono {p : ℝ} (hp : 0 ≤ p) {i j} (h : b.height i ≤ b.height j) :
    b.score p j ≤ b.score p i := by
  unfold score
  gcongr

variable [Nonempty G]

lemma depth_pos : 0 < b.depth := div_pos b.positive (Nat.cast_pos.mpr Fintype.card_pos)

lemma depth_le : b.depth ≤ b.W :=
  div_le_self b.positive.le (by exact_mod_cast Fintype.card_pos)

lemma mesh_pos : 0 < b.mesh := div_pos b.depth_pos (Nat.cast_pos.mpr b.nonzero)

lemma line_mono : Monotone b.line :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) b.mesh_pos.le

lemma line_bounds {k : ℕ} (hk : k ≤ b.n) : b.line k ∈ Set.Icc 0 b.depth :=
  ⟨b.line_zero ▸ b.line_mono (Nat.zero_le _), (b.line_mono hk).trans_eq b.line_end⟩

lemma upper_mono : Monotone b.upper :=
  fun _ _ h => b.line_mono (Nat.add_le_add_right h 1)

lemma upper_bounds (i) : b.upper i ∈ Set.Icc 0 b.depth :=
  b.line_bounds i.isLt

lemma up_bounds (j a) : b.up j a ∈ Set.Icc 0 b.depth :=
  b.upper_bounds _

lemma height_mono : Monotone b.height :=
  fun _ _ h => Finset.sum_le_sum (fun a _ => b.upper_mono (h a))

lemma anti_score {p : ℝ} (hp : 0 ≤ p) : Antitone (b.score p) :=
  fun _ _ h => b.score_mono hp (b.height_mono h)

lemma height_bounds (j) : b.height j ∈ Set.Icc 0 (d * b.depth) := by
  refine ⟨Finset.sum_nonneg (fun a _ => (b.up_bounds j a).1), ?_⟩
  calc
    _ ≤ ∑ _a : Fin d, b.depth := Finset.sum_le_sum (fun a _ => (b.up_bounds j a).2)
    _ = _ := by simp

lemma score_bound {p : ℝ} (hp : 0 ≤ p) (j) : |b.score p j| ≤ p * (d * b.depth) := by
  rw [score, abs_mul, abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  have lo : 0 ≤ 𝔼 i, b.height i := Finset.expect_nonneg (fun i _ => (b.height_bounds i).1)
  have hi : (𝔼 i, b.height i) ≤ d * b.depth :=
    Finset.expect_le Finset.univ_nonempty (fun i _ => (b.height_bounds i).2)
  obtain ⟨hj, hj'⟩ := b.height_bounds j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Nonempty G]

lemma roundup {v : ℝ} (hv : v ∈ Set.Icc 0 b.depth) :
    ∃ i, v ≤ b.upper i ∧ b.upper i ≤ v + b.mesh := by
  suffices ∀ k, 0 < k → k ≤ b.n → v ≤ b.line k →
      ∃ i, v ≤ b.upper i ∧ b.upper i ≤ v + b.mesh from
    this b.n b.nonzero le_rfl (hv.2.trans_eq b.line_end.symm)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro _ hk h
    rcases le_or_gt (b.line k) v with hvk|hvk
    · refine ⟨⟨k,hk⟩, h, ?_⟩
      exact (b.line_step k).trans_le (add_le_add_left hvk _)
    · have pos : 0 < k := Nat.pos_of_ne_zero (by
        rintro rfl
        exact hvk.not_ge (b.line_zero.trans_le hv.1))
      exact ih pos (Nat.le_of_succ_le hk) hvk.le

/-- Score gain retained when rounding upwards. -/
lemma improve {p : ℝ} (hp : 0 ≤ p) (i : b.Idx)
    (v : Fin d → ℝ) (hv : ∀ a, v a ∈ Set.Icc 0 b.depth)
    (δ : ℝ) (h : (∑ a, v a) + δ ≤ b.height i) :
    ∃ j, v ≤ b.up j ∧ b.score p i + p * (δ - d * b.mesh) ≤ b.score p j := by
  choose j lo hi using fun a => b.roundup (hv a)
  refine ⟨j, lo, ?_⟩
  have hj : b.height j ≤ (∑ a, v a) + d * b.mesh := by
    calc
      _ ≤ ∑ a, (v a + b.mesh) := Finset.sum_le_sum (fun a _ => hi a)
      _ = _ := by simp [Finset.sum_add_distrib]
  unfold score
  linear_combination p * h + p * hj

end Bins

end OAI.NumberTheory.BSD.C14.Many
