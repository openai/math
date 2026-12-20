module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Test
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Sync
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# Reduction to groups with exchangeable alignment
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

def AlignSplitting (C : Sheet) [C.Tensor] [C.Length] [C.Ranked] : Prop :=
  ∀ (K : Type) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K],
    Bi K → Exchange.Alignable K →
    ∀ {X : C.Ob}, 0 < X.rk → ∀ L : Label (X * X).End K, L.IsCocycle →
      ∃ M : Label X.End K, L.Splits M

class ReduceTask : Prop where
  reduce (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] : AlignSplitting C → RepSplitting C

end OAI.NumberTheory.BSD.RADCOM.Split
