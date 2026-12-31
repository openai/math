module

public import OAI.NumberTheory.Langlands.TimeGroup
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.HilbRepDefs

/-! A unit marker fixed by the time action, present at some Lie level.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

def HasStill {K : Type} [Group K] [TopologicalSpace K] (H : HilbRep (TimeGroup K)) : Prop :=
  ∃ (v : H) (q : LieQuotient K), ‖v‖ = 1 ∧ ∀ g : TimeGroup K, q.proj g.2 = 1 → H.ρ g v = v

end OAI.NumberTheory.Langlands.BlochKato.TP
