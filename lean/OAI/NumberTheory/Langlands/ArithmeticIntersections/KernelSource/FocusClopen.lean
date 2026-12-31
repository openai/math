module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Focus

/-! # Focusing with clopen phase set -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

/-- Focusing on any given band and entire clopen phase set,
constant in phase on that set (for splitting). -/
def CanFocusClopen (k : KernelSource R G) : Prop :=
  ∀ {w : ℝ}, 0 < w →
    ∀ (I : Set (Multiplicative ℝ)), IsOpen I → I.Nonempty →
    ∀ (U : Set G), IsClopen U → U.Nonempty →
    ∀ c > 0, ∃ f, k.Focus w (I ×ˢ U) c f ∧
      ∀ t, ∀ g ∈ U, ∀ h ∈ U, f (t, g) = f (t, h)

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
