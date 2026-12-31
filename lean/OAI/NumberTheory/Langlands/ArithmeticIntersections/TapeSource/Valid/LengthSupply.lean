module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeSource

/-! # Arbitrary lengths are available -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeSource.Valid

variable {R : Arith} {t : TapeSource R}

theorem allLengths_neutral (h : t.Valid) : AllLengths R.N where
  exists_len r hr := by
    have hd : 0 ≤ r / t.mult := div_nonneg hr h.mult_pos.le
    exact ⟨(h.neutral hd).inN, (h.rank hd).trans (mul_div_cancel₀ _ h.mult_pos.ne')⟩

theorem allLengths_generic (h : t.Valid) : AllLengths R.G where
  exists_len r hr := by
    obtain ⟨X, hx⟩ := h.allLengths_neutral.exists_len r hr
    exact ⟨R.nGen X, hx⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeSource.Valid
