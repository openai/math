module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.RealizationTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.DivideRun

/-! # Bonus to BX for all positive-integer divisions on the ordinary side -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith Selection

def Display.Plus {B : Base} [HaveSun] [Full B.R] {K : LabelKit}
    {T : Meters.Script K} (D : Display B T) : Prop :=
  ∃ m : Mixer D.lift.regs, Divisions (D.screen.run D.lift) m Set.univ

/-- Target includes both publication (`Retain`) and all integer
divisions (for physical use `Persistence.Power`; ordinary by
`Display.Plus`). -/
structure TheoryPlus : Prop extends Retain where
  book [HaveSun] :
    ∃ C : GField → ℝ, (∀ F, 0 ≤ C F) ∧
      ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
        ∃ P : Book B T C u, P.Valid ∧ ∀ o, (P.ordinary o).Plus

theorem TheoryPlus.theory (h : TheoryPlus) : Theory where
  toRetain := h.toRetain
  book := by
    intro _
    obtain ⟨C,_,hs⟩ := h.book
    refine ⟨C,?_⟩
    intro B _ T u
    obtain ⟨P,hP,_⟩ := hs B T u
    exact ⟨P,hP⟩

theorem TheoryPlus.editions [HaveSun] (h : TheoryPlus) :
    ∃ C : GField → ℝ, (∀ F, 0 ≤ C F) ∧
      ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
        ∃ P : Edition B T C u, P.Valid ∧ ∀ o, (P.ordinary o).Plus := by
  obtain ⟨C,hC,hs⟩ := h.book
  refine ⟨C,hC,?_⟩
  intro B _ T u
  obtain ⟨P,hP,w⟩ := hs B T u
  have := h.toRetain
  obtain ⟨D,hD,e,_⟩ := hP.edition
  exact ⟨D,hD,fun o => by rw [e]; exact w o⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
