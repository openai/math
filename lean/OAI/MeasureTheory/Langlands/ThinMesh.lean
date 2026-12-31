module

public import OAI.MeasureTheory.Langlands.ThinBoundaries

/-!
# Partitions of compact Lie groups with controlled boundary
-/

@[expose] public section

namespace OAI.MeasureTheory.Langlands

open NumberTheory.Langlands

variable (G : Type*) [Group G] [TopologicalSpace G]
    [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]

/-- A nested system of partitions into sets with thin boundary.
The mesh tends to zero geometrically, and both the number of cells and the
boundary constant are allowed to grow geometrically. -/
structure ThinMesh where
  /-- Number of cells at each level. -/
  N : ℕ → ℕ
  /-- Cells. -/
  cell (n : ℕ) (i : Fin (N n)) : Set G
  /-- Growth constant. -/
  A : ℝ
  one_le_A : 1 ≤ A
  nonempty (n i) : (cell n i).Nonempty
  pairwise (n) : Pairwise (Function.onFun Disjoint (cell n))
  cover (n) : ⋃ i, cell n i = Set.univ
  refine (n i) : ∃ j, cell (n+1) i ⊆ cell n j
  bound (n) : (N n : ℝ) ≤ A ^ (n+1)
  thin (n i) : ThinBoundary (cell n i) (A ^ (n+1)) 1
  small (n i) : ∀ x ∈ cell n i, ∀ y ∈ cell n i,
    ∃ X : LieAlg G, ‖X‖ ≤ (2:ℝ)⁻¹ ^ n ∧ x * LieAlg.exp X = y

end OAI.MeasureTheory.Langlands
