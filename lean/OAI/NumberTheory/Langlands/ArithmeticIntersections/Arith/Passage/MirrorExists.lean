module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Mirror
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring.MirrorPass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationAPI.ConjugationClosure

/-!
# Conjugation of passages
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage

variable {I : Type} {U : UFrame I} {R R' : I → Arith} {S S' : Arith}

theorem exists_mirror (p : Passage U R S)
    (r : ∀ i, Reversal (R' i) (R i)) (s : Reversal S S') :
    ∃ q : Passage U R' S', Nonempty (p.Mirror q r s) := by
  have := ReversalAPI.proved
  have := ConjugationAPI.proved
  obtain ⟨_, ⟨t⟩⟩ := exists_reversal p.T
  obtain ⟨_, ⟨l⟩⟩ := exists_reversal p.L
  obtain ⟨_, ⟨c⟩⟩ := ConjugationAPI.conjugate t l p.s
  obtain ⟨_, ⟨d⟩⟩ := ConjugationAPI.conjugate t s p.outMap
  exact ⟨_, ⟨Mirroring.mirror p r c d⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage
