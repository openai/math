module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Geometry
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Interval cutoffs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Stars.Window

variable {a b d x : ℝ}

open Real

private theorem pos_aux (hd : 0 < d) :
    0 < smoothTransition ((x-(a-d))/d) * smoothTransition (((b+d)-x)/d) ↔
      x ∈ Set.Ioo (a-d) (b+d) := by
  rw [lt_iff_le_and_ne, and_iff_right (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)),
    ne_comm]
  simp [smoothTransition.zero_iff_nonpos, div_le_iff₀ hd]

/-- A smooth cutoff with plateau `[a,b]` and positive on `(a-d,b+d)` for `d>0`. -/
def plateau (a b d : ℝ) : Window :=
  if hd : 0 < d then {
    toFun := fun x => smoothTransition ((x-(a-d))/d) * smoothTransition (((b+d)-x)/d)
    nonneg' := fun _ => mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    smooth' :=
      (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
        (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
    compact' := HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := a-d) (b := b+d)) (by
        intro x hx
        exact Set.Ioo_subset_Icc_self ((pos_aux hd).mp (lt_of_le_of_ne
          (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)) (Ne.symm hx))))
  } else 0

theorem plateau_apply (hd : 0 < d) : plateau a b d x =
    smoothTransition ((x-(a-d))/d) * smoothTransition (((b+d)-x)/d) := by
  rw [plateau, _root_.dite_eq_left hd]

theorem plateau_pos (hd : 0 < d) :
    0 < plateau a b d x ↔ x ∈ Set.Ioo (a-d) (b+d) := by rw [plateau_apply hd, pos_aux hd]

theorem plateau_one (hd : 0 < d) (hx : x ∈ Set.Icc a b) : plateau a b d x = 1 := by
  rw [plateau_apply hd, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul] <;>
    rw [le_div_iff₀ hd] <;> linarith [hx.1, hx.2]

theorem plateau_le_one (a b d x : ℝ) : plateau a b d x ≤ 1 := by
  by_cases hd : 0 < d
  · rw [plateau_apply hd]
    exact (mul_le_of_le_one_right (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)
  · simp [plateau, hd]

end BSD.P3.Stars.Window

namespace BSD.P3.Stars.Window

instance : Mul Window where
  mul u v := {
    toFun := u.toFun * v.toFun
    nonneg' := fun _ => mul_nonneg (u.nonneg _) (v.nonneg _)
    smooth' := u.smooth.mul v.smooth
    compact' := v.compact.mul_left
  }

@[simp] theorem mul_apply (u v : Window) (x : ℝ) : (u * v) x = u x * v x := rfl

end BSD.P3.Stars.Window

end OAI.NumberTheory.BirchSwinnertonDyer
