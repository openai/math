module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spine
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Zenith
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Keystone
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exterior

/-! Assembly for Theorem 1.1.3 -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

public theorem spine : Spine := by
  obtain ⟨z⟩ := zenith_exists
  exact Workshop.Prize.spine (determinantCharge_iff.mp (keystone _ (HalfDay.approved Filter.univ_mem)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
