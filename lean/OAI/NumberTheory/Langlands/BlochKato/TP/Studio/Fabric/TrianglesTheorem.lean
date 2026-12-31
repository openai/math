module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Triangles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Jaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loupe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost

/-!
# Triangle guard theorem (statement)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Fabric

/-- Any Grip cuts give coverage. -/
def GuardGrip {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
    (F : Fabric R (Paint K)) : Prop :=
  ∀ ⦃i j : ℕ⦄ ⦃p : Seam K⦄ ⦃x y : Pole K⦄,
    i ≠ j → 0 ≤ p → p.Grip x y → F.Guard {mark i x, mark j y} (seam i j p)

def TrianglesTheorem : Prop :=
  ∀ ⦃E : Point⦄ ⦃K : Type⦄ [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    ⦃F : Fabric E.R (Paint K)⦄ ⦃P : Packets K⦄ ⦃b : ℕ → ℝ⦄ ⦃k : Finset ℕ → ℝ⦄,
    JawAPI K → (∀ i, 0 < b i) → F.Loupe → F.Polished →
    F.Loom (P.bed b) (shortRoad K) → F.Boost (P.bed b) (shortRoad K) →
    F.Bounds (P.bed b) (shortRoad K) →
    F.Invoice (P.bed b) (shortRoad K) k →
    F.GuardGrip → F.Triangles

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
