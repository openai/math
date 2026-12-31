module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Valid.Wing

/-!
# Padded target for band-truncated signal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Config

open Vertical Filter MeasureTheory

variable {I J W : Type} {r : Config I J W}
variable {q : Plane} {s : Bool}

def low (r : Config I J W) (i : I) (s : Bool) (q : Plane) : ℝ :=
  min (r.head i q) (⨅ j, r.F i s j q)

open Classical in
/-- Desired price on the band-truncated signal. -/
def peak (r : Config I J W) (i : I) (q : Plane) : ℝ :=
  if q ∈ r.band true then r.low i true q
  else if q ∈ r.band false then r.low i false q
  else r.head i q

lemma peak_le (r : Config I J W) (i q) : r.peak i q ≤ r.head i q := by
  unfold peak; split
  · exact min_le_left ..
  split
  · exact min_le_left ..
  exact le_rfl

lemma peak_head (r : Config I J W) (i) (h : ∀ s, q ∉ r.band s) :
    r.peak i q = r.head i q := by simp [peak,h]

namespace Valid

variable (hr : r.Valid)
include hr

lemma peak_band (i) (h : q ∈ r.band s) : r.peak i q = r.low i s q := by
  unfold peak
  cases s
  · rw [ite_eq_right (fun k => Bool.false_ne_true (hr.sign_unique h k)),ite_eq_left h]
  · rw [ite_eq_left h]

lemma peak_center (i) (h : |q.im| < r.near) : r.peak i q = r.trunc i q := by
  rw [r.peak_head _ (fun _ k => (hr.near_far k).1.not_gt h),r.trunc_center _ h]

variable [Finite J]

lemma peak_F (i j) (h : q ∈ r.band s) : r.peak i q ≤ r.F i s j q := by
  rw [hr.peak_band _ h, low]
  exact (min_le_right ..).trans (ciInf_le (Set.finite_range _).bddBelow j)

variable [Nonempty J]

lemma peak_trunc (i) :
    ∀ᵐ q ∂volume, q ∈ hr.body → r.trunc i q ≤ r.peak i q ∧
      r.peak i q ≤ max (r.trunc i q) (r.g q) := by
  filter_upwards [hr.ae_body] with q h hq
  rcases h hq with h|⟨s,h⟩
  · rw [hr.peak_center i h]; exact ⟨le_rfl,le_max_left ..⟩
  rw [hr.trunc_band i h]
  constructor
  · rw [hr.peak_band i h, low, profile]
    exact min_le_min le_rfl (le_ciInf fun j =>
      (ciInf_le (Set.finite_range _).bddBelow j).trans (le_max_left ..))
  · by_cases k : r.peak i q ≤ r.g q
    · exact k.trans (le_max_right ..)
    refine le_max_of_le_left (le_min (r.peak_le i q) (le_ciInf fun j => ?_))
    rcases le_max_iff.mp (hr.peak_F i j h) with k'|k'
    · exact k'
    · exact (k (k'.trans (add_le_of_nonpos_right (hr.d_neg i s j).le))).elim

end Valid

end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
