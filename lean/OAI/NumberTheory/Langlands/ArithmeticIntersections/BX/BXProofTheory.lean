module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.RealizationTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXProofRecipe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXProofRetain

/-! # Simultaneous realization from recipes -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

open Arith

variable [Selection.Theory] [Carry.Theory] [Digit.API] [Marking.TransportAPI] [First.BX]

/-- Close on a specified literal companion, given the
return/exhaustion recipe. -/
theorem Recipe.book [HaveSun] {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]
    {a : Reel.Archive B} (ha : a.Valid)
    {T C u} (h : Recipe T C u (literal a)) :
    ∃ P : Book B T C u, P.Valid ∧ P.archive = a := by
  obtain ⟨D,hD⟩ := h.collection
  exact ⟨⟨D,a⟩, ⟨hD,ha⟩, rfl⟩

theorem theoryOfRecipes
    (g : ∀ (B : Base) [B.Valid], B.R.Grouping ∧ B.R.GroupingEval)
    (h : ∀ [HaveSun], ∃ C, ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
        ∃ a : Reel.Archive B, a.Valid ∧ Recipe T C u (literal a)) :
    Theory where
  toRetain := retain
  book := by
    intro _
    obtain ⟨C,h⟩ := h
    refine ⟨C, ?_⟩
    intro B _ T u
    obtain ⟨_, _⟩ := g B
    obtain ⟨_, ha, r⟩ := h B T u
    obtain ⟨P,hP,_⟩ := r.book ha
    exact ⟨P,hP⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
