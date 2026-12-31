module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI

/-!
# Strict trimming
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Cardinal

/-- Trimming with no change on coherent objects. -/
class TrimStrict : Prop where
  trim (L : Arith) [Coherent L] :
    ∃ (T : Arith) (s : Map T L),
      Function.Bijective s.c.obj ∧
      s.c.IsEquiv ∧ s.Strong ∧ Coherent T ∧ IsDense T ∧ Trimmed T ∧
      ∀ κ, ℵ₀ ≤ κ → L.SizeLE κ → T.SizeLE κ

instance [TrimStrict] : TrimAPI where
  trim L _ := by
    obtain ⟨T,s,_,h⟩ := TrimStrict.trim L
    exact ⟨T,s,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
