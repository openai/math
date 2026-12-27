module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Reset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Cash

/-!
# Star buffers

Thresholds will be `width root + extraPole.degree ≥ buffer + margin`
(high) and `… ≤ -buffer - margin` (low). For split surjection
of sections from a rectangle under strict leaf inequalities we
charge a further `bonus`. For surjection on shrinking, we may
enlarge the threshold further.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

variable (r : Ribbon)

def buffer : ℝ :=
  ∑ i ∈ r.leaves, (r.star.spoke i).cash r.scale (r.width i)

/-- Supplement for rectangle activation. -/
def bonus : ℝ :=
  ∑ i ∈ r.leaves, (r.star.spoke i).bonus (r.width i)

/-- Cost for resetting active widths at v; increases are free.
Also applies when spectator widths are being increased at v. -/
def resetFee (v : Place ℚ) (b : ℝ → ℝ) : ℝ :=
  ∑ i ∈ r.leaves, (r.star.spoke i).toll v (min (b i - r.width i) 0)

lemma buffer_nonneg : 0 ≤ r.buffer :=
  Finset.sum_nonneg fun _ _ => Spoke.cash_nonneg ..

lemma bonus_nonneg : 0 ≤ r.bonus :=
  Finset.sum_nonneg fun _ _ => Spoke.bonus_nonneg ..

lemma resetFee_nonneg (v b) : 0 ≤ r.resetFee v b :=
  Finset.sum_nonneg fun _ _ => Spoke.toll_nonneg ..

lemma resetFee_zero (v) {b} (h : r.width ≤ b) : r.resetFee v b = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [min_eq_right (sub_nonneg.mpr (h i)), Spoke.toll_zero]

/-- Cost for returning after raising. -/
abbrev raiseFee (v) := (r.raise v).resetFee v r.width


lemma buffer_reset (v b) :
    (r.reset v b).buffer =
      ∑ i ∈ r.leaves, (r.star.spoke i).cash r.scale (b i) := by
  simp [buffer]

lemma bonus_reset (v b) :
    (r.reset v b).bonus =
      ∑ i ∈ r.leaves, (r.star.spoke i).bonus (b i) := by
  simp [bonus]

lemma resetFee_reset (w a v b) :
    (r.reset w a).resetFee v b =
      ∑ i ∈ r.leaves, (r.star.spoke i).toll v (min (b i - a i) 0) := by
  simp [resetFee]

lemma buffer_keep (s : Set ℝ) :
    (r.keep s).buffer =
      ∑ i ∈ (r.keep s).leaves, (r.star.spoke i).cash r.scale (r.width i) := rfl

lemma buffer_keep_le (s) : (r.keep s).buffer ≤ r.buffer :=
  Finset.sum_le_sum_of_subset_of_nonneg (r.leaves_keep s) fun _ _ _ => Spoke.cash_nonneg ..

lemma bonus_keep_le (s) : (r.keep s).bonus ≤ r.bonus :=
  Finset.sum_le_sum_of_subset_of_nonneg (r.leaves_keep s) fun _ _ _ => Spoke.bonus_nonneg ..

lemma resetFee_keep_le (s v b) : (r.keep s).resetFee v b ≤ r.resetFee v b :=
  Finset.sum_le_sum_of_subset_of_nonneg (r.leaves_keep s) fun _ _ _ => Spoke.toll_nonneg ..

@[simp] lemma buffer_keep_empty : (r.keep ∅).buffer = 0 := by
  have : (r.keep ∅).leaves = ∅ := by ext; simp
  simp [buffer,this]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
