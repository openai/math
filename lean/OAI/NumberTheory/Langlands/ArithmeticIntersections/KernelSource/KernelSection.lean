module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore
public import OAI.NumberTheory.Langlands.Profile.Thin
public import OAI.NumberTheory.Langlands.Sb.BoxPlus

/-!
Paper 1: section test and largest section (`transfer:sections`).
We tensor in the order (coefficient, tape), opposite to the display
convention in the manuscript.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {P : PrimePlaces R} (k : KernelSource R G) (s : Sample P G)
  (w : ℝ) (A : R.Bundle) (X : A.Cut)

/-- Individual test, right translated by `z`. -/
def test (f : Profile G) (z : TimeGroup G) : Sb (A.gen ⊗ₒ (k.T w).gen) :=
  (s.act A z X).boxPlus (k.ker w (f.right z))

/-- Asymptotic test criterion for sections. -/
def IsSection (Y : Sb (A.gen ⊗ₒ (k.T w).gen)) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ f in Profile.thin G, ∀ z,
    gap Y (k.test s w A X f z) ≤ k.mult * f.mass * ε

open Classical in
/-- Greatest section (default bottom). -/
def sections : Sb (A.gen ⊗ₒ (k.T w).gen) :=
  if h : ∃ Y, IsGreatest {Z | k.IsSection s w A X Z} Y then h.choose else ⊥

/-- Diagonal in the order (coefficient with the `f` condition, testing tape).
If the two sources are numbered 1 and 2 in that order, this is the manuscript's
`D_{21}(f)`, transported through the tensor braiding. -/
def diagonal (k k' : KernelSource R G) (s : Sample P G) (w v : ℝ) (f : Profile G) :
    Sb ((k.T w).gen ⊗ₒ (k'.T v).gen) :=
  k'.sections s v (k.T w) (k.ker w f)

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
