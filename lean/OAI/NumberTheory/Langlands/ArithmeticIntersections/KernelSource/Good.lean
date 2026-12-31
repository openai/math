module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valid

/-! Kernel source over a sample, satisfying all input axioms of the kernel theorem. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {P : PrimePlaces R}

namespace KernelSource

/-- Input criteria of the kernel theorem. -/
structure Good (k : KernelSource R G) (s : Sample P G) (m : ℝ) : Prop
    extends k.Laws s m where
  sample : s.Valid m

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
