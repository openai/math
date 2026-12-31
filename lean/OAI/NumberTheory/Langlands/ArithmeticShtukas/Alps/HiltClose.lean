module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hilt
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.HiltProof

/-!
# Hilt closure
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

theorem hilt : Hilt := by
  exact ⟨fun sno => Tale.passes sno⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
