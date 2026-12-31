module

public import OAI.NumberTheory.Langlands.DG.Strictify
import OAI.NumberTheory.Langlands.DG.Straight.Bia
import OAI.NumberTheory.Langlands.DG.CommaReflect
import OAI.NumberTheory.Langlands.DG.Fibration

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open _root_.CategoryTheory

private theorem strictify_step {C D : DGCat.{0}} {E : DGCat} [Stable C] [Stable D]
    (F : Enh C D) (J : Strict D E) (j : J.QFF) (T : Strict C E)
    (e : T.enh ≅ (J.post C.bar).obj F) :
    ∃ (R : DGCat.{0}) (p : Strict R C) (q : Strict R D),
      Stable R ∧ p.QEquiv ∧ q.Fib ∧ Nonempty (F.comp p.enh ≅ q.enh) := by
  obtain ⟨R,s,p,q,hp,hq,⟨a⟩⟩ := T.square J j
    (fun X => ⟨F.ob X, ⟨((vert E X).h.mapIso e).symm⟩⟩)
  refine ⟨R,p,q,s,hp.2,hq,⟨?_⟩⟩
  have := (j.post R.bar).full
  have := (j.post R.bar).faithful
  apply (J.post R.bar).h.preimageIso
  change (J.post R.bar).obj _ ≅ (J.post R.bar).obj _
  rw [Strict.post_comp, ← J.enh_comp q.enh, ← J.comp_enh q]
  have b : T.enh.comp p.enh ≅ (J.comp q).enh := by rwa [← Strict.comp_enh]
  exact (p.enh.pre E).h.mapIso e.symm ≪≫ b

theorem strictifyLawProof : StrictifyLaw where
  strictify {C D} _ _ F := by
    obtain ⟨T,⟨e⟩⟩ := Straight.bia ((D.J.post C.bar).obj F)
    exact strictify_step F D.J D.J_qff T e

end OAI.NumberTheory.Langlands.DG
