module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LogInterval

/-!
# Scales and intervals for high sensor batches

This module is used in scheduling the high sensor batches (§ "High sensors" in the
activation argument). Each batch corresponds to one interval of horizontal coordinates.
It will use one sensor per lane.

We work in logarithmic scale coordinates. For a batch centered at `z`, a sensor reads at
horizontal coordinate `s` as follows: its read ceiling is

`a * s - C * |s - exp z|`

with fixed `C` and depth `a` determined by the stage of the batch.

* `b.window r` is a closed interval containing the nonnegative locus of this tent
  as a subset of its interior.
* On the concentric `b.core r`, we are above `(3/4)*a*s`. The `b.halfCore r` leaves
  extra margin in logarithmic distance, so it can be used to certify the next stage.
* `backed` (predicate) records the half-core reads in a history.

Here `r : Radius` is the common control on logarithmic sizes.

The sensors themselves aren't needed to construct a schedule. Verifying the tent bounds
and instantiating the activation inequality for this kind of batch is separate from
the scheduling theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

/-- Log-radius of the outer windows. Small enough that scales therein are comparable. -/
structure Radius where
  outer : ℝ
  outer_pos : 0 < outer
  outer_small : outer ≤ 1 / 4

namespace Radius

variable (r : Radius)

/-- Log-radius of each core interval. -/
def inner : ℝ := r.outer / 1000

lemma inner_pos : 0 < r.inner := div_pos r.outer_pos (by norm_num)

lemma inner_small : r.inner ≤ 1 / 4 := by unfold inner; linarith [r.outer_small]

end Radius

inductive Stage
| first
| second
| third

namespace Stage

def depth : Stage → ℝ
| first => 1 / 2
| second => 1 / 5
| third => 1 / 16

lemma depth_bounds (i : Stage) : 1 / 16 ≤ i.depth ∧ i.depth ≤ 1 / 2 := by
  cases i <;> norm_num [depth]

/-- Stage transition with at least a factor two of depth slack. -/
def CanBack (source target : Stage) : Prop := target.depth ≤ source.depth / 2

lemma first_canBack : first.CanBack second := by norm_num [CanBack, depth]

lemma second_canBack : second.CanBack third := by norm_num [CanBack, depth]

end Stage

/-- A batch, with center in logarithmic coordinates. -/
structure Batch where
  stage : Stage
  center : ℝ

namespace Batch

variable (b : Batch) (r : Radius)

def scale : ℝ := exp b.center

lemma scale_pos : 0 < b.scale := exp_pos _

lemma log_scale : log b.scale = b.center := log_exp _

def left : ℝ := exp (b.center - r.outer)
def right : ℝ := exp (b.center + r.outer)
def window : Set ℝ := Set.Icc (b.left r) (b.right r)
def core : Set ℝ := Set.Icc (exp (b.center - r.inner)) (exp (b.center + r.inner))
def halfCore : Set ℝ :=
  Set.Icc (exp (b.center - r.inner / 2)) (exp (b.center + r.inner / 2))

lemma left_pos : 0 < b.left r := exp_pos _

lemma left_lt_scale : b.left r < b.scale := exp_lt_exp.mpr (by linarith [r.outer_pos])

lemma scale_lt_right : b.scale < b.right r := exp_lt_exp.mpr (by linarith [r.outer_pos])

private lemma exp_outer_le : exp r.outer ≤ 2 := by
  have hro : |r.outer| ≤ 1 := by rw [abs_of_pos r.outer_pos]; linarith [r.outer_small]
  have h := (abs_le.mp (abs_exp_sub_one_le hro)).2
  rw [abs_of_pos r.outer_pos] at h
  linarith [r.outer_small]

lemma half_scale_le_left : b.scale / 2 ≤ b.left r := by
  rw [left, exp_sub]
  exact div_le_div_of_nonneg_left b.scale_pos.le (exp_pos _) (exp_outer_le r)

lemma right_le : b.right r ≤ b.scale * 2 := by
  rw [right, exp_add]
  exact mul_le_mul_of_nonneg_left (exp_outer_le r) b.scale_pos.le

variable {b r} {s : ℝ}

lemma mem_window : s ∈ b.window r ↔ 0 < s ∧ |log s - b.center| ≤ r.outer :=
  mem_log_Icc

lemma mem_core : s ∈ b.core r ↔ 0 < s ∧ |log s - b.center| ≤ r.inner :=
  mem_log_Icc

lemma mem_halfCore : s ∈ b.halfCore r ↔ 0 < s ∧ |log s - b.center| ≤ r.inner / 2 :=
  mem_log_Icc

lemma halfCore_subset_window : b.halfCore r ⊆ b.window r := by
  intro s hs
  rw [mem_halfCore] at hs
  exact mem_window.mpr ⟨hs.1, hs.2.trans (by unfold Radius.inner; linarith [r.outer_pos])⟩

lemma core_of_near_halfCore {t : ℝ} (hs : s ∈ b.halfCore r) (ht : 0 < t)
    (hnear : |log t - log s| ≤ r.inner / 2) : t ∈ b.core r := by
  rw [mem_halfCore] at hs
  exact mem_core.mpr ⟨ht, (abs_sub_le _ (log s) _).trans (by linarith [hs.2])⟩

end Batch

/-- A group of batches to install at once. -/
abbrev Block := List Batch

/-- Installation schedule, newest block first. -/
abbrev Hist := List Block

/-- Already installed half-core can back `target` at `s`. -/
def backed (r : Radius) (hist : Hist) (target : Stage) (s : ℝ) : Prop :=
  ∃ b ∈ hist.flatten, b.stage.CanBack target ∧ s ∈ b.halfCore r

/-- The schedule covers large horizontal coordinates modulo dilation by `ell`. -/
def Covers (r : Radius) (hist : Hist) (ell : ℝ) : Prop :=
  ∀ᶠ s in Filter.atTop, ∃ n : ℕ, ∃ b ∈ hist.flatten, s / ell ^ n ∈ b.core r

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
