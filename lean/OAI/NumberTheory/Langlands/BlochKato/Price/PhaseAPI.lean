module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
public import OAI.NumberTheory.Langlands.BlochKato.Price.GlueAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.HomeAPI

/-!
# Phase realization and extension

Core interface used by arc and pair theory. We also use the
space operations in SpaceAPI.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

/-- `price:thm:phase` (i), realization part of (ii), and (iii);
also simultaneous licenses, constructive direction. -/
class PhaseAPI : Prop extends HomeAPI, GlueAPI where
  /-- Phase and space agree. -/
  phase_iff {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
    (hs : s.Nonempty) {φ : Profile k I} :
    φ.Phase s ↔ φ.Space s
  /-- (i). -/
  perfect {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
    (C : Room k s) (hs : s.Nonempty) :
    ∃ D : Room k s, D.Perfect ∧ C.Embeds D
  /-- (ii), realization. -/
  realize {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
    {φ : Profile k I} (h : φ.Space s) :
    ∃ C : Room k s, C.Perfect ∧ C.profile = φ
  /-- (iii), phase space gluing. Width specification expressed using
  any chosen realizing rooms for the input spaces. -/
  amalgamate {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}
    {C : Room k s} {D : Room k t}
    (h : C.profile.Space s) (h' : D.profile.Space t)
    (overlap : (s ∩ t).Nonempty)
    (eq : C.profile.cut (s ∩ t) = D.profile.cut (s ∩ t)) :
    ∃ E : Room k (s ∪ t), E.profile.Space (s ∪ t) ∧
      E.profile.cut s = C.profile ∧ E.profile.cut t = D.profile ∧ C.AdditiveWidth D E
  /-- Simultaneous, strict license attachments. -/
  simultaneous {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
    {φ : Profile k I} (h : φ.Space s)
    {J : Type} {t : J → Set I} (C : ∀ j, Room k (t j))
    (ne : ∀ j, (t j).Nonempty) (sub : ∀ j, t j ⊆ s)
    (le : ∀ j, (C j).profile ≤ φ) :
    ∃ D : Room k s, D.profile = φ ∧ ∀ j, (C j).Embeds D

end OAI.NumberTheory.Langlands.BlochKato.Price
