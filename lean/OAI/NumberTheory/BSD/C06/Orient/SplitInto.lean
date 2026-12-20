module

public import OAI.NumberTheory.BSD.C06.Orient.RankStage
public import OAI.NumberTheory.BSD.C06.Split.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Splitting a compact group cocycle in some extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.RankStage

open ShaFiniteness Stage

/-- A solution to each splitting problem in rank stage S can be found in
some rank stage satisfying P. -/
def SplitInto (S : RankStage) (P : RankStage → Prop) : Prop :=
  ∀ (G : Type) [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (A : S.C.Obj), 0 < A.vol →
    ∀ z : Label (A ⊗ₒ A).Cut G, z.IsCocycle →
    ∃ T, P T ∧ ∃ f : S.Map T, ∃ s : Label (f.F.obj A).Cut G,
      ((f.F.root A).tens (f.F.root A)).label z = s.coboundary

end OAI.NumberTheory.BSD.C06.RankStage
