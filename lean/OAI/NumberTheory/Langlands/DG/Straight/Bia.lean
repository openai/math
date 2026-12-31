module

public import OAI.NumberTheory.Langlands.DG.Straight.Restrictor.EvalIso
public import OAI.NumberTheory.Langlands.DG.Straight.Detect

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Straight

open DGCat Diag Shape Vec

variable {C : DGCat.{0}}


open _root_.CategoryTheory

variable {K : Shape}

/-- A property of the image of a morphism under `F` holds in particular
for the arrows in any diagram obtained by postcomposition with `F`. -/
private theorem on_post {A B : DGCat} (F : Strict A B) (X : Diag K A)
    (P : ∀ {x y}, B.hom x y → Prop)
    (h : ∀ {x y} (p : A.hom x y), P (F.map p)) :
    ∀ ⦃i j⦄ (a : K.edge i j), P (((F.post K).obj X).on a) := by
  intro i j a
  rw [Strict.post_on]
  exact h _

theorem tight_replacement (X : Diag K (C ⇉ vec)) :
    ∃ Y : Diag K (C ⇉ vec), Tight Y ∧ (∀ k, Rigid (Y.ob k)) ∧ Nonempty (Y ≅ X) := by
  obtain ⟨R⟩ := (inferInstance : Nonempty (Restrictor C.y))
  refine ⟨_,?_,(fun k => (rigid_iff _).mpr ?_),R.post_iso X⟩
  · exact on_post R.t.out X (@Thin C.bar vec) R.thin
  · exact R.object _

/-- Strictify either argument of an enhanced bifunctor to vector complexes. -/
theorem bia (X : Enh C (K ⤇ vec)) :
    ∃ T : Strict C (K ⤇ vec), Nonempty (T.enh ≅ X) := by
  obtain ⟨Y,t,h,⟨e⟩⟩ := tight_replacement ((swapDiag C.bar K vec).obj X)
  obtain ⟨T,u⟩ := (rigid_iff _).mp (rigid_swap t h)
  refine ⟨T,?_⟩
  have n : Nonempty ((swapDiag K C.bar vec).obj Y ≅
      ((swapDiag K C.bar vec).comp (swapDiag C.bar K vec)).obj X) :=
    ⟨(swapDiag K C.bar vec).h.mapIso e⟩
  rw [← u,swapDiag_swapDiag] at n
  exact n

end Straight
end OAI.NumberTheory.Langlands.DG
