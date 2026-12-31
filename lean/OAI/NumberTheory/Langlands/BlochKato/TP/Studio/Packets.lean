module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamTranslate

/-!
# Packet calculus

An abstract packet space via its kernel. For use in frame arguments we package padding
at two disjoint positive supports at center 0 and a fixed positive null majorant.
By translation, this gives pad costs near distant centers. All constants may depend on
the finite level, not the input seam there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

def Seam.Apart (p : Seam G) (r : ℝ) (q : Seam G) : Prop :=
  ∀ ⦃z w⦄, p z ≠ 0 → q w ≠ 0 → r ≤ |z.1.toAdd - w.1.toAdd|

structure Packets (G : Type*) [Group G] [TopologicalSpace G] where
  null : Submodule ℝ (Seam G)
  flip : ∀ {p : Seam G}, p ∈ null → p.flip ∈ null
  translate : ∀ {p : Seam G}, p ∈ null → ∀ t, p.translate t ∈ null
  screen : ∃ p ∈ null, p.Level (coarse G) ∧ ∀ z, exp (-cone 4 z.1.toAdd) ≤ p.bal z
  pad : ∀ K : OpenNormalSubgroup G,
    ∃ (E : Bool → Set ℝ) (k : ℕ) (C : ℕ → ℝ),
      (∀ i, E i ⊆ Set.Ici 0) ∧ (∀ x ∈ E false, ∀ y ∈ E true, 1 ≤ |x - y|) ∧
      (∀ j, 0 ≤ C j) ∧
      ∀ (i : Bool) (p : Seam G), p.Level K →
        ∃ q : Seam G, 0 ≤ q ∧ q.Level K ∧ q - p ∈ null ∧
          (∀ z, q z ≠ 0 → z.1.toAdd ∈ E i) ∧
          ∀ j, q.weight j ≤ C j * p.size (1 / 4) (j+k)

namespace Packets

variable (P : Packets G)

def arm (q : Bool → Bool → Seam G) (i : Bool) : Seam G := q i true + q i false
def both (q : Bool → Bool → Seam G) : Seam G := arm q false + arm q true

/-- A switch pair as in Synthetic I. Here we require a unit gap between time supports of
the two arms, useful for tame guard costs. -/
structure Switch (p : Seam G) (q : Bool → Bool → Seam G) : Prop where
  nonneg : ∀ i s, 0 ≤ q i s
  plus : ∀ i, q i true - p ∈ P.null
  minus : ∀ i, q i false + p ∈ P.null
  apart : (arm q false).Apart 1 (arm q true)

variable [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The masses of a switch or larger. -/
def Allows (p : Seam G) (a b : ℝ) : Prop :=
  ∃ q, P.Switch p q ∧ (both q).mass ≤ a ∧ (both q).flip.mass ≤ b

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
