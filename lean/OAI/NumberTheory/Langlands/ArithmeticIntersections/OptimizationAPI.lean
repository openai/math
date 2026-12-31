module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-! Interface for `transfer:optimization`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

class OptimizationAPI : Prop where
  laws {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ} :
    ∀ {k : KernelSource R G}, k.Good s m → s.OptimizerLaws

lemma KernelSource.Good.optimizerLaws [OptimizationAPI]
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    {k : KernelSource R G} (hg : k.Good s m) : s.OptimizerLaws :=
  OptimizationAPI.laws hg

end OAI.NumberTheory.Langlands.ArithmeticIntersections
