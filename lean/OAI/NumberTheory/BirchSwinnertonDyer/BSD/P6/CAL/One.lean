module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Tangent

/-!
# Rank-one calibration
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

theorem one_exact :
    (E 7).rank = 1 ∧
    (E 7).analyticRank = 1 ∧
    (E 7).leadingCoeff = (E 7).B ∧
    0 < (E 7).B := by
  exact L.aligned

theorem one_goal : Interpolation.Goal (E 7) := by
  obtain ⟨hr,ha,hl,hp⟩ := one_exact
  exact ⟨ha.trans hr.symm, by rw [hl]; exact Complex.norm_of_nonneg hp.le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL
