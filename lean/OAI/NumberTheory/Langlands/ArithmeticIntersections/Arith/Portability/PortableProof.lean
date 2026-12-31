module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Theorem.PortableStatement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Copy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI

/-!
# Portable: assembling calculus:portable

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability


theorem Room.escapes {R : Arith} {V : Set R.Place} (h : Room V) : Escapes V := by
  obtain ⟨ι,hi,v,c,r,f⟩ := h
  let j := Infinite.natEmbedding ι
  exact ⟨v ∘ j, fun _ _ n => c (j.injective.ne n), fun _ => r _,
    fun _ hw => Filter.Eventually.of_forall fun _ => f _ _ hw⟩

theorem portable [Engine] [PlaceBridgeAPI] [DiagonalAPI]
    [FormCompleteAPI] [LimitRetAPI] : Theorem where
  same l _ _ b _ hs h a := by
    have := FormCompleteAPI.limit l
    have := LimitRetAPI.diagRet l
    rw [← law_copy b]
    exact Engine.correct hs (h.room _) a
  move b h := h.copy b
  escape p _ h := (h.room p).escapes

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
