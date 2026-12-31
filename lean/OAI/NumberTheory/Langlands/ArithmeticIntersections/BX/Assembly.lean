module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Returns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Theater
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXProofRecipe
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXProofRetain

/-! # BX assembly, including divisions at integer rates -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

theorem recipes [Meters.HaveTheater] [Reel.ReturningAPI] [Reel.PaintAPI] [HaveSun] :
    ∃ C, (∀ F, 0 ≤ C F) ∧ ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
    ∃ b : Reel.Archive B, b.Valid ∧ Recipe T C u (literal b) := by
    obtain ⟨C,hC,h⟩ := Meters.HaveTheater.theater
    refine ⟨C,hC,?_⟩
    intro B _ T u
    obtain ⟨κ,hκ⟩ := B.exists_ec
    obtain ⟨b,hb,w⟩ := h B κ hκ T u
    have r : Recipe T C u (literal b) := by
      refine ⟨hb.exhausts hκ,fun E hE => ?_⟩
      obtain ⟨A,hA,full,m,g,a,P,hm,ht,hs,ha,ac,hP⟩ := w E hE
      exact ⟨A,hA,full,literal a,P,ac.returns hb ha hκ ht hs hm,hP⟩
    exact ⟨b,hb,r⟩

theorem assembly [Meters.HaveTheater] [Reel.ReturningAPI] [Reel.PaintAPI]
    [HaveGroupingKit] [Selection.Theory] [Carry.Theory] [Digit.API]
    [Marking.TransportAPI] [First.BX] :
    TheoryPlus where
  toRetain := retain
  book := by
    intro _
    obtain ⟨C,hC,h⟩ := recipes
    refine ⟨C,hC,?_⟩
    intro B _ T u
    obtain ⟨b,hb,r⟩ := h B T u
    obtain ⟨D,hD,s⟩ := r.collection_plus
    exact ⟨⟨D,b⟩,⟨hD,hb⟩,s⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
