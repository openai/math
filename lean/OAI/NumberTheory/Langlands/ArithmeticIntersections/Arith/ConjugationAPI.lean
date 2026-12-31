module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-!
# Conjugation theorems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S R' S' : Arith}

class ConjugationAPI : Prop where
  conjugate {R R' S S' : Arith} (r : Reversal R R') (s : Reversal S S')
      (m : Map R S) :
    ∃ n : Map R' S', Nonempty (Conjugation r s m.toTMap n.toTMap)
  strong_iff {R R' S S' : Arith} {r : Reversal R R'} {s : Reversal S S'}
      {m : Map R S} {n : Map R' S'} (c : Conjugation r s m.toTMap n.toTMap) :
    m.Strong ↔ n.Strong

/-- Reversal of EC (within the size bound). -/
class ReversalECAPI : Prop where
  ec {R S : Arith} (r : Reversal R S) {Λ} : R.EC Λ → S.SizeLE Λ → S.EC Λ
  scale {R : Arith} {Λ} (h : R.EC Λ) (t) : (R.scale t).EC Λ

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
