module

public import OAI.ArithmeticGeometry.Langlands.Word.Defs
import OAI.NumberTheory.Langlands.CardModulus

public section

namespace OAI.ArithmeticGeometry.Langlands.Word

open NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma card (n : ℕ) :
    Fintype.card (Word K n) = (resChar K).val ^ (n * absDegree K) := by
  rw [← Nat.card_eq_fintype_card]
  exact integers.card_quotient_span_p_pow K n

end OAI.ArithmeticGeometry.Langlands.Word
