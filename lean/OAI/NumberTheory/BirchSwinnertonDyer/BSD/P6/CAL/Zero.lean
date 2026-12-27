module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Odd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI

/-!
# Rank-zero calibration
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

theorem value_exact : (E 1).entireL 1 = (E 1).period / 8 := by
  exact L.center

theorem zero_exact : (E 1).entireL 1 = (E 1).B ∧ 0 < (E 1).B := by
    rw [B_one (fun p hp => (Kol.odd p hp).1), value_exact]
    exact ⟨by simp, div_pos (E 1).period_pos (by norm_num)⟩

theorem zero_value : (E 1).entireL 1 ≠ 0 ∧ ‖(E 1).entireL 1‖ = (E 1).B := by
  obtain ⟨e,h⟩ := zero_exact
  rw [e]
  exact ⟨Complex.ofReal_ne_zero.mpr h.ne', Complex.norm_of_nonneg h.le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL
