module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-! Interface: core action. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

class CoreAPI : Prop where
  action {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Coherent R] [Arith.NeutralTensor R]
      {P : PrimePlaces R} {s : Sample P G} {m : ℝ} :
    s.Valid m → s.Action

lemma Sample.Valid.action [CoreAPI]
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {R : Arith} [Arith.Coherent R] [Arith.NeutralTensor R]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ} (hs : s.Valid m) : s.Action :=
  CoreAPI.action hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections
