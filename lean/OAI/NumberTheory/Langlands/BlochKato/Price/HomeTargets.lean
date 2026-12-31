module

public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceOccurs
public import OAI.NumberTheory.Langlands.BlochKato.Price.GlueAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Embeds

/-!
# Weak compatibility of rooms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}

/-- Profiles fit in a common room. -/
def Room.Compatible (C : Room k s) (D : Room k t) : Prop :=
  ∃ φ : Profile k I, φ.Occurs (s ∪ t) ∧ C.profile ≤ φ ∧ D.profile ≤ φ

end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Finite conflict criterion
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I} {p : Finset I}

/-- `price:thm:conflict` for a license C on a finite subpatch of
D. Compatibility here is equivalent to room amalgamation. -/
def FiniteConflict (C : Room k (p : Set I)) (D : Room k s) : Prop :=
  C.Compatible D ↔
    ∀ t : Test k I, t.On p →
      ∀ g f : C.V, 0 < C.h f → C.toPre.Deal t.Q g t.P f →
        ∀ z : ℕ → D.V,
          D.h (D.toPre.eval t.P z) * C.h f ≤ D.h (D.toPre.eval t.Q z) * C.h g

end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Amalgamation theorem
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}

/-- `price:thm:gluing`, apart from specification of the external
product pre-room (stated separately).

For rooms on overlapping positions, the matching condition on
every finite nonempty subset of the overlap is equivalent both to
weak compatibility and to strong amalgamation. In the finite
overlap case one phase suffices. -/
structure Amalgamation (C : Room k s) (D : Room k t) : Prop where
  weak : C.Match D ↔ C.Compatible D
  strong :
    C.Match D ↔
      ∃ E : Room k (s ∪ t), C.Embeds E ∧ D.Embeds E ∧ C.AdditiveWidth D E
  overlap (φ : Profile k I)
    (h : φ.Phase (s ∩ t))
    (c : C.profile.cut (s ∩ t) ≤ φ)
    (d : D.profile.cut (s ∩ t) ≤ φ) :
    C.Match D

end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Simultaneous licenses
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I J : Type} [NormedField k] [IsUltrametricDist k] {t : J → Set I}

/-- Phase space licensing all the rooms. -/
def Licenses (s : Set I) (C : ∀ j, Room k (t j)) : Prop :=
  ∃ φ : Profile k I, φ.Space s ∧ ∀ j, (C j).profile ≤ φ

/-- `price:pairs:simultaneous`, criterion (scalar aspect separately). -/
structure Simultaneous (s : Set I) (C : ∀ j, Room k (t j)) : Prop where
  weak : Licenses s C ↔ ∃ φ : Profile k I, φ.Occurs s ∧ ∀ j, (C j).profile ≤ φ
  strong : Licenses s C ↔ ∃ D : Room k s, ∀ j, (C j).Embeds D

end OAI.NumberTheory.Langlands.BlochKato.Price
