module

public import OAI.NumberTheory.Langlands.Base.DualityAPI
import OAI.NumberTheory.Langlands.Base.DualConjugation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeparationTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalECAPI.ReversalECClosure
import OAI.NumberTheory.Langlands.OCDual

/-!
# Closure for basic duality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

theorem DualBaseAPI.proved : DualBaseAPI := by
  have := separationTransport
  have := ReversalAPI.proved
  have := ReversalECAPI.proved
  exact {
    exists_dual := fun A => by
      obtain ⟨_, ⟨r⟩, hs⟩ := ReversalAPI.exists_reversal A.R
      exact ⟨A.reverseBase r, hs, r, A.dual_reverseBase r⟩
    full := fun {_ _ r} _ _ => r.full
    trimmed := fun {_ _ r} _ _ => r.trimmed
    ambient := fun {_ _ r} _ _ => r.ambient
    regular := Dual.regular
    ordinary := Dual.ordinary
    separates := fun {_ _ r _} _ _ h => by
      have := r.full
      exact h.reversal r
    ec := fun {_ _ r _} _ => ReversalECAPI.ec r
  }

theorem HaveDual.proved : HaveDual := by
  have := DualBaseAPI.proved
  exact DualBaseAPI.haveDual

end OAI.NumberTheory.Langlands.Base
