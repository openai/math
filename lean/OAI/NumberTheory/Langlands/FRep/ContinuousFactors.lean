module

public import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.NumberTheory.Langlands.FRep.FRepFactors

/-!
# Continuity and semisimplification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


variable {k : Type} [Field k] [TopologicalSpace k] {G : Type*} [Group G] [TopologicalSpace G]
  {X Y Z : FRep k G}

lemma SES.isContinuous (e : X.SES Y Z) (h : Y.IsContinuous) :
    X.IsContinuous ∧ Z.IsContinuous := by
  obtain ⟨i, p, ex⟩ := e
  exact ⟨h.of_injective i ex.injective, h.of_surjective p ex.surjective⟩

lemma IsContinuous.ss [IsTopologicalRing k] (h : X.IsContinuous) : X.ss.IsContinuous :=
  ss_preserves SES.isContinuous IsContinuous.prod h

end OAI.NumberTheory.Langlands.FRep
