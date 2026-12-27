module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Metric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtReal


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Common _root_.CategoryTheory CategoryTheory Log Lambda

variable {C : Context} (P : Pool C) (Y : GS ℚ) [Y.IsSplitSemiAV]

/-- The key already vanishes. -/
theorem stamp_zero : P.stamp Y = 0 := by
  refine Frame.key_zero _ ((P.lie Y.emptyMotive).onBasis (Module.finBasis ℚ Y.Lie)) (fun i => ?_) (fun p i => ?_)
  · rw [Columns.onBasis_col, lie_col_toReal]
    rfl
  · rw [Columns.onBasis_col, lie_col_toFinite, ← finLie_col]
    rfl

theorem charge_zero : P.charge Y = 0 := by
  rw [charge_eq_reduce,stamp_zero,map_zero]

namespace Origins

variable {P Y} (o : Origins P Y)

lemma hasSum_shift (b) : HasSum (o.shift b) 0 := by
  rw [← cl_zero_iff,cl_shift,charge_zero]

theorem hasSum (η : Hodge Y) (h : η ≠ 0) :
    HasSum (fun v => -Real.log (o.gauge v η)) 0 := by
  rw [← cl_zero_iff,cl_gauge _ η h,charge_zero]

end Origins

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
