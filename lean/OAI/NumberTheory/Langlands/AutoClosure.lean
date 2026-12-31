module

public import OAI.NumberTheory.Langlands.AutoApprox
public import OAI.NumberTheory.Langlands.AutRealization
import OAI.NumberTheory.Langlands.ApproxPoint.ApproxBuild
import OAI.NumberTheory.Langlands.AutoGrowth.Growth
import OAI.NumberTheory.Langlands.MGL.LevelHeight

/-!
# Closure: adelic smoothing and growth bounds
-/

public section

namespace OAI.NumberTheory.Langlands

theorem haveAutoApprox : HaveAutoApprox := by
  exact ApproxPoint.prove

theorem haveAutoGrowth : HaveAutoGrowth := by
  apply AutoGrowth.prove
  intro n F _ _ _
  refine ⟨2, 1, zero_lt_one, fun g m hm => ?_⟩
  obtain ⟨r, hr, h, hh⟩ := MGL.exists_level_shift g
  refine ⟨_, mul_pos hm hr, ?_, hh m⟩
  rw [Nat.cast_mul, mul_comm _ (r : ℝ), one_mul]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m)

end OAI.NumberTheory.Langlands
