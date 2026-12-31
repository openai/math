module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Access.Access
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.RealizationTheory

/-! # Ordinary access from BX -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open BX First Arith

theorem First.access_of_bx [BX.Theory] : Access where
  narrow o T B _ := by
    obtain ⟨C,h⟩ := editions
    obtain ⟨D,hD⟩ := h B T (Basis.ofFrame o)
    have g := hD.ordinary ⟨o,rfl⟩
    exact ⟨_,_,_,_,g.lift,g.mirror,g.screen⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
