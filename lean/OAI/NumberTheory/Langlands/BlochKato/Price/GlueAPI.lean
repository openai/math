module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Embeds
public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile

/-!
# Gluing: sufficiency interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}

namespace Room

/-- On every finite patch of the overlap, the two rooms are dominated
by a common phase (complete profiles, not just local environments). -/
def Match (C : Room k s) (D : Room k t) : Prop :=
  ∀ p, Active (s ∩ t) p →
    ∃ φ : Profile k I,
      φ.Phase p ∧ C.profile.cut p ≤ φ ∧ D.profile.cut p ≤ φ

/-- Inclusion-exclusion width, in the finite case. -/
def AdditiveWidth (C : Room k s) (D : Room k t) (E : Room k (s ∪ t)) : Prop :=
  ∀ p q : Finset I, (↑p : Set I) = s → (↑q : Set I) = t →
    E.width (p ∪ q) = C.width p + D.width q - C.width (p ∩ q)

end Room

/-- Sufficiency in `price:thm:gluing` (a stronger external product
construction supplies this). -/
class GlueAPI : Prop where
  glue {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}
    {C : Room k s} {D : Room k t} (overlap : (s ∩ t).Nonempty) (m : C.Match D) :
    ∃ E, C.Embeds E ∧ D.Embeds E ∧ C.AdditiveWidth D E

end OAI.NumberTheory.Langlands.BlochKato.Price
