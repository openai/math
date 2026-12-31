module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room

/-!
# Room embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Room

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}

structure Hom.Faithful {C : Room k s} {D : Room k t} (F : Hom C D) : Prop where
  site (i) : Function.Injective (F.site i)
  map : Function.Injective F.map

/-- A particularly strong kind of extension, by faithful strict maps. -/
def Embeds (C : Room k s) (D : Room k t) : Prop :=
  ∃ F : Hom C D, F.Faithful

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
