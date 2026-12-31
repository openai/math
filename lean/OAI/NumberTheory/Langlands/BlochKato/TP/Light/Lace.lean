module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic

/-!
# Light: pixel cells of an anchor

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

/-- Finite decomposition of an anchor into disjoint cells with a sample in each. -/
structure Lace (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] where
  I : Type
  [fin : Fintype I]
  cell : I → Anchor K
  tag : I → TimeGroup K
  nonneg (i) : 0 ≤ cell i
  apart : Pairwise fun i j => cell i ⊓ cell j = 0
  spot (i) : 0 < cell i (tag i)

attribute [instance] Lace.fin

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Lace
variable (l : Lace K)

def pole (i : l.I) : Pole K := Pole.anchor (l.cell i)
def total : Pole K := ∑ i, l.pole i

/-- `U` to be chosen neighborhood of the identity. -/
def Fine (U : Set (TimeGroup K)) : Prop :=
  ∀ i, ∀ z ∈ tsupport (l.cell i), z / l.tag i ∈ U

end Lace

/-- Incidence of a cell pair with a seam. -/
def Spots (a b : Anchor K) (F : Profile K) : Prop :=
  ∃ x ∈ tsupport a, ∃ y ∈ tsupport b, x / y ∈ tsupport F

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
