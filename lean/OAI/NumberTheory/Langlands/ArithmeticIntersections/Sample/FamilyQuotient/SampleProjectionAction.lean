module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleProjection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-!
# Quotients on horizontal wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample

open scoped Ac

open ArithmeticIntersections

open Function TimeGroup Topology

variable {R : Arith} {P : PrimePlaces R}
  {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s : Sample P G} {t : Sample P H}
  {A : R.Bundle} {X : A.Cut}
variable [R.NeutralTensor] [IsTopologicalGroup G] [IsTopologicalGroup H]
  {f : TimeGroup G →ₜ* TimeGroup H}

open WireSys SubRightAct

theorem FamilyQuotient.quotient (h : s.FamilyQuotient t f) (hs : s.Action) (ht : t.Action) :
    s.D.QuotientAction t.D f.toMonoidHom := by
  refine ⟨h.surjective, ⟨?_, ?_⟩, ?_⟩
  · exact fun _ p hp => (hs.D_mem p).mpr (h.core ((ht.D_mem p).mp hp))
  · intro z X p hp
    rw [eval_comp, hs.D_eval, ht.D_eval]
    exact h.act hs ((ht.D_mem p).mp hp) z
  · ext X p
    rw [mem_fix, hs.D_mem, ht.D_mem, h.core_iff hs]
    simp_rw [hs.D_eval]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample
