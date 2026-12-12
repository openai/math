module

public import OAI.NumberTheory.EffectiveVojta.Quotation
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TheoryExtension

/-!
# A uniform criterion for search on a promise domain

A request supplies a single finite theory. For each promised input, candidate
outputs form a directed family whose members cannot all fail in a saturated
model of the theory.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable {C : Type u} {I O : Type} [Primcodable I] [Primcodable O]
  [Nonempty I] [Nonempty O] [Named I] [Named O]

/-- Ask the many-sorted model whether output `o` is bad for input `i`. -/
def test (M : ManySortedModel C) (Bad : C → I → O → Prop) (i : I) (o : O) : Prop :=
  M.fn (.quote I ⟶ₛ .quote O ⟶ₛ .prop) (tag% "Shadow.Bad") Bad (M.quote i) (M.quote o)

/-- We want an algorithm, on promised input `i : I`, to return `o : O`
such that `Bad c i o` holds for **no** context `c : C`.

* Construct a single event.
* For each promised input, rule out the scenario when **all** outputs from some
  candidate set `E` are simultaneously bad in a many-sorted model with the event property.
* There is a directedness requirement on this set. Witnesses to this, and even
  the set itself, needn't be computable.

(We will also need a tag collision check.) -/
structure Request (P : I → Prop) (Bad : C → I → O → Prop) where
  U : ManySortedModel C → Prop
  evt : Event U
  ready : ∀ i, P i → ∃ E : Set O,
    (∀ M, U M → ¬∀ o ∈ E, M.test Bad i o) ∧
    (∀ a ∈ E, ∀ b ∈ E, ∃ t ∈ E,
      ∀ M, U M → M.test Bad i t → M.test Bad i a ∧ M.test Bad i b)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
