module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRow.Row
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem HaveTapeSource.proved : HaveTapeSource := by
  have : WindowTranslation := by
    constructor
    intro R v s _ a b c d _ hh
    have eq : Arith.width a b = Arith.width c d := by simp [Arith.width,hh]
    exact ⟨v.translate eq,v.translate_pull eq, s.translate_sp eq,
      fun e _ => e.len_translate eq⟩
  have := HaveTapeRank.proved
  have := HaveTapeRow.proved
  have := Arith.EvalRank.proved
  exact tapeSourceProof

end OAI.NumberTheory.Langlands.ArithmeticIntersections
