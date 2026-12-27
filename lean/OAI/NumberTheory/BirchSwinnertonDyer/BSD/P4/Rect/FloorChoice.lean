module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Flooring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

/-- Floor for high resolution/global finishing. -/
abbrev Cfg.bottomFloor (_p : Cfg) : ℝ := -Real.log 2

abbrev Cfg.bottomWeight (p : Cfg) : Flooring p := .constant p.bottomFloor

lemma Cfg.bottomWeight_le (p : Cfg) : p.bottomWeight ≤ p.topWeight := by
  intro i
  exact le_trans (neg_nonpos.mpr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    (mul_nonneg (by norm_num) p.T_pos.le)

namespace BottomWeight
attribute [scoped instance] Cfg.bottomWeight
end BottomWeight

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
