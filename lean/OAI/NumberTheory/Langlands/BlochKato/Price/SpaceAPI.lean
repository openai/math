module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Pull
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceGeo

/-!
# Space operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

namespace Profile

/-- Change of labels. -/
structure Atlas (φ : Profile k I) (s : Set I) : Prop where
  pull_cut {J : Type} {f : J → I} {t : Set J} (h : Set.MapsTo f t s) (ne : t.Nonempty) :
    ((φ.pull f).cut t).Space t
  comp {J L : Type} (f : J → I) (g : L → J) : (φ.pull f).pull g = φ.pull (f ∘ g)
  zero {J : Type} {f g : J → I} {t : Set J} (hf : Set.MapsTo f t s)
    (hg : Set.MapsTo g t s) (eq : ∀ j ∈ t, φ.dist (f j) (g j) = 0) :
    (φ.pull f).cut t = (φ.pull g).cut t
  /-- Glue even when overlaps are not identified, by making
  corresponding positions zero-distance apart. -/
  join {J : Type} {ψ : Profile k J} {t : Set J}
    (h : ψ.Space t) {A : Type} [Nonempty A] (f : A → I) (g : A → J)
    (hf : ∀ a, f a ∈ s) (hg : ∀ a, g a ∈ t) (eq : φ.pull f = ψ.pull g) :
    ∃ ξ : Profile k (I ⊕ J), ξ.Space (Sum.inl '' s ∪ Sum.inr '' t) ∧
      ξ.pull Sum.inl = φ ∧ ξ.pull Sum.inr = ψ ∧
      ∀ a, ξ.dist (.inl (f a)) (.inr (g a)) = 0

end Profile

class SpaceAPI : Prop extends PhaseAPI, GeoAPI where
  atlas {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
    {φ : Profile k I} (h : φ.Space s) : φ.Atlas s

namespace Profile.Space

variable [SpaceAPI] {φ : Profile k I}

theorem atlas (h : φ.Space s) : φ.Atlas s := SpaceAPI.atlas h

end Profile.Space

end OAI.NumberTheory.Langlands.BlochKato.Price
