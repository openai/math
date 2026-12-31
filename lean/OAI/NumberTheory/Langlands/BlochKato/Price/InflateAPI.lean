module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Embeds

/-!
# Adding unused positions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

class InflateAPI : Prop where
  inflate {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}
    (C : Room k s) (hs : s.Nonempty) (h : s ⊆ t) :
    ∃ D : Room k t, C.Embeds D

end OAI.NumberTheory.Langlands.BlochKato.Price
