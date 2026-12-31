module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorTheory.ColorFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Closure

/-!
# Field and scalar assertions of the completed tape
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

variable {s : Spindle R} {A : Palettes R} {S : Set GField} {r : ℝ}

theorem assembly
    [Full R] [Ambient R] (hs : s.Valid A S r) (hg : A.Good S) :
    let t := s.complete A.P r
    s.Closes A S r ∧ t.Structured ∧ t.DepthLaws ∧ t.RankLaws ∧
    ∀ {U : Arith} [Full U] (rev : Reversal R U) (Q : PrimePlaces U),
      Q.Valid → (∀ p, rev.Reflects (A.P.place p) (Q.place p)) →
      t.Turns rev Q := by
  have := ColorTheory.proved
  have h := hs.closes hg
  exact ⟨h, h.valid.structured, h.valid.depthLaws, h.valid.rankLaws,
    fun _ _ => h.valid.turns⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
