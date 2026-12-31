module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
public import OAI.NumberTheory.Langlands.Shutter.Strip
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Clipping frequency and charging age
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections Shutter
variable {L : ℝ} {I : Box L}

/-- Log-frequency position clipped to I. -/
def coord (I : Box L) (x) :=
  min I.band.hi (Real.log (max I.band.lower x))

lemma coord_mono (I : Box L) : Monotone (coord I) :=
  fun _ _ h => min_le_min le_rfl
    (Real.log_le_log (lt_max_of_lt_left I.band.lower_pos) (max_le_max le_rfl h))

lemma coord_left {x} (h : x ≤ I.band.lower) : coord I x = I.band.lo := by
  rw [coord,max_eq_left h,FBand.lower,Real.log_exp,min_eq_right I.band.lt.le]

lemma coord_right {x} (h : I.band.upper ≤ x) : coord I x = I.band.hi :=
  min_eq_left ((Real.log_exp _).ge.trans
    (Real.log_le_log I.band.upper_pos (h.trans (le_max_right ..))))

lemma coord_lo (I : Box L) (x) : I.band.lo ≤ coord I x :=
  le_min I.band.lt.le ((Real.log_exp _).ge.trans
    (Real.log_le_log I.band.lower_pos (le_max_left ..)))

lemma coord_hi (I : Box L) (x) : coord I x ≤ I.band.hi := min_le_left ..

lemma coord_exp {x} (h : I.band.lo ≤ x) (k : x ≤ I.band.hi) :
    coord I (Real.exp x) = x := by
  rw [coord,FBand.lower,max_eq_right (Real.exp_le_exp.mpr h),Real.log_exp,min_eq_right k]

lemma coord_span {x y} (h : coord I x < coord I y) :
    x ≤ Real.exp (coord I x) ∧ Real.exp (coord I y) ≤ y := by
  constructor
  · have k := lt_of_lt_of_le h (coord_hi _ _)
    unfold coord at k ⊢
    rw [min_eq_right (by by_contra! g; rw [min_eq_left g.le] at k; exact k.false),
      Real.exp_log (lt_max_of_lt_left I.band.lower_pos)]
    exact le_max_right ..
  · have k : I.band.lower ≤ y := by
      by_contra! g
      rw [coord_left g.le] at h
      exact not_lt_of_ge (coord_lo ..) h
    unfold coord
    rw [max_eq_right k]
    exact (Real.exp_le_exp.mpr (min_le_right ..)).trans
      (Real.exp_log (I.band.lower_pos.trans_le k)).le

structure Tax (I : Box L) where
  freq : Strip
  pos : 0 < freq.lo
  lo : freq.lo ≤ I.band.lower
  hi : I.band.upper ≤ freq.hi

namespace Tax
variable (r : Tax I)

lemma pos' : 0 < r.freq.hi := r.pos.trans_le r.freq.ok

def clock (u) := max 0 (min (u/r.freq.hi) I.age)

lemma mono : Monotone r.clock :=
  fun _ _ h => max_le_max le_rfl (min_le_min (div_le_div_of_nonneg_right h r.pos'.le) le_rfl)
lemma nn (u) : 0 ≤ r.clock u := le_max_left ..
lemma le (u) : r.clock u ≤ I.age := max_le I.pos.le (min_le_right ..)
lemma zero : r.clock 0 = 0 := by simp [clock,I.pos.le]

lemma clock_eq {x} (h : 0 ≤ x) (k : x ≤ I.age) :
    r.clock (r.freq.hi*x) = x := by
  rw [clock,mul_comm, mul_div_cancel_right₀ _ r.pos'.ne', min_eq_left k,max_eq_right h]

lemma speed {u t} (p : 0 ≤ t) (h : t ≤ u) :
    r.clock u - r.clock t ≤ (u-t)/r.freq.hi := by
  rw [sub_div,sub_le_iff_le_add]
  have g := div_nonneg p r.pos'.le
  have k := div_le_div_of_nonneg_right h r.pos'.le
  rcases le_total (t/r.freq.hi) I.age with e|e
  · conv_rhs => rw [clock,min_eq_left e,max_eq_right g,sub_add_cancel]
    exact max_le (g.trans k) (min_le_left ..)
  · conv_rhs => rw [clock,min_eq_right e,max_eq_right I.pos.le]
    exact (r.le u).trans (le_add_of_nonneg_left (sub_nonneg.mpr k))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tax
