module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile

/-!
# Bringing back a profile
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Remote

/-- Even the complete profile on a patch is already a profile of a room on that patch alone.
Here 'complete' allows arbitrary environments, not just the ones on the patch. -/
def Home : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k]
    {s : Set I} (R : Room k s) {p : Finset I}, Active s p →
    ∃ D : Room k (p : Set I), D.profile = R.profile.cut p ∧ D.width p = R.width p

end Remote
end OAI.NumberTheory.Langlands.BlochKato.Price
