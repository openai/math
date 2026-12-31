module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette

/-!
# Base geometry for Grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Grid
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Fixed geometry. The test predicate is the same as `Seam.Grip` (repeated here
for import economy). Separation need only be pointwise. -/
def Packets.space (P : Packets K) (b : ℕ → ℝ) : Grid.Space (Pole K) (Seam K) where
  bed := P.bed b
  null := P.null.toAddSubgroup
  sep p q := ∀ z, min (p z) (q z) ≤ 0
  test p x y :=
    ∃ a b : Anchor K, 0 ≤ a ∧ 0 ≤ b ∧ x = Pole.anchor a ∧ y = Pole.anchor b ∧
      ∀ z w : TimeGroup K, 0 < a z → 0 < b w →
        a z + Real.exp (-(z * w⁻¹).1.toAdd) * b w ≤ p (z * w⁻¹)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
