module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Triad

/-!
# Triangular guard property for concrete frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {R K : Type} [Ring R] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Two arms with a shared axis; guard between the two other axes.
Arms must be compact; the guard seam need not be. -/
def Fabric.Triangles (F : Fabric R (Paint K)) : Prop :=
  ∀ ⦃i j k : ℕ⦄, i ≠ j → i ≠ k → j ≠ k →
    ∀ ⦃a b f : Seam K⦄, 0 ≤ a → 0 ≤ b → 0 ≤ f →
      HasCompactSupport a → HasCompactSupport b →
      Triad a b f → F.Guard {seam i j a, seam i k b} (seam j k f)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
