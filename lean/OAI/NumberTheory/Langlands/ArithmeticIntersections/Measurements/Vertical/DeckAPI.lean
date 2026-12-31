module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Core
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-!
# Gate estimate for full template decks

Companion to `GateAPI`. This is the only matrix gate law needed above gate theory,
aside from the laws already in GateAPI.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

open Template

variable {s : Scale} {V : Type}

/-- Turn a deck into a gate, substituting chosen signals. -/
abbrev deckGate (g : Deck s p V) (z : V → Signal p L) : Gate s p L where
  time := 0
  src := .ofSlots g.slots
  dst := .ofSlots g.slots
  I := g.Flag
  score := g.score
  val l t i y x := MvPolynomial.bind₁ (fun j => z j l) (g.val t i y x)

/-- Bound for pricing decks over supplied variables. -/
class DeckAPI : Prop where
  bound {p : ℕ} [Fact p.Prime] {N L V : Type} [Nontrivial N] [Finite L] [Finite V]
    (c : LocalScene p N) {K : Kit c.s p N L} (hK : K.Good)
    {z : V → Signal p L} {w : V → ℝ}
    (live : ∀ j, K.Live 0 (z j)) (sup : ∀ j, Supply c 1 K (0,0) (z j) (w j))
    {g : Deck c.s p V} (hg : g.Legal c.frame w)
    {T : Stamp c.s p N L} (ht : T.Legal K.osc) :
    (deckGate g z).Legal K.osc ∧
    c.frame.quoteGate c.reader K.osc T (deckGate g z) ≤ bill c K T

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
