module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pull

/-!
# Assignments of labels in a possibly larger room

Named profiles always use the room's complete prices.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k]

/-- The profile occurs in a room, assigning labels to positions in the room.
The room may have other positions, and the assignment need not be injective. -/
def Profile.Occurs (φ : Profile k I) (s : Set I) : Prop :=
  ∃ (J : Type) (t : Set J) (C : Room k t) (f : I → J),
    Set.MapsTo f s t ∧ φ = (C.profile.pull f).cut s

theorem Room.occurs {s : Set I} (C : Room k s) : C.profile.Occurs s :=
  ⟨I, s, C, id, Set.mapsTo_id _, by rw [Profile.pull_id, C.profile_cut]⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
