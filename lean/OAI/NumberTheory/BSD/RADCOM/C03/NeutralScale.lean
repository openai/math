module
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

/-- Neutral bundles of all nonnegative ranks. -/
public instance (W : Coh) [W.Scaled] : W.N.FullScale where
  has_scale r hr := by
    rcases hr.eq_or_lt with h|h
    · exact ⟨0, (by simp [← h])⟩
    obtain ⟨A,-,-,ha,-,e,-⟩ := Scaled.exists_scale (W := W) r h
    refine ⟨A.narrow ha, ?_⟩
    rw [← r_widen, Ob.widen_narrow]
    exact e

end OAI.NumberTheory.BSD.RADCOM.Coh
