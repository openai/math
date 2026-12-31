module

public import OAI.NumberTheory.Langlands.DG.LinRich
public import OAI.NumberTheory.Langlands.DG.Diag.VertexTest

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace lin

open _root_.CategoryTheory Limits Vec Arity _root_.OAI.NumberTheory.Langlands.DG.Left
open Module (Basis)

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
variable {i : A} {D : DGCat} {F : Enh (lin A) D} {X : D.Obj}
variable {u : X ⟶ F.ob i} {v : F.ob i ⟶ X}

variable {E : DGCat}

def HasFree (i : A) (X : D.Obj) : Prop :=
  ∃ F : Enh (lin A) D, ∃ u, Free F i X u

def HasCofree (i : A) (X : D.Obj) : Prop :=
  ∃ F : Enh (lin A) D, ∃ v, Cofree F i X v

variable (H : Proper A) (J : Strict D E) (q : J.QFF) (r : Rich E)

include H

theorem HasFree.post (t : HasFree i X) : HasFree i (J.obj X) := by
  obtain ⟨_,_,w⟩ := t
  exact ⟨_,_,w.post H J⟩

theorem HasCofree.post (t : HasCofree i X) : HasCofree i (J.obj X) := by
  obtain ⟨_,_,w⟩ := t
  exact ⟨_,_,w.post H J⟩

include q r

theorem Free.descend (t : Free F i X u) : (focus D i).Reflects (Y := F) u := by
  intro G
  apply (Diag.left_post q (i := (i : (lin A).bar.Obj)) F u G).mp
  exact (t.post H J).reflects_rich r _

theorem Cofree.descend (t : Cofree F i X v) : (focus D i).Coreflects (Y := F) v := by
  intro G
  apply (Diag.right_post q (i := (i : (lin A).bar.Obj)) F v G).mp
  exact (t.post H J).coreflects_rich r _

variable [Stable D]

theorem HasFree.descend (i : A) (X : D.Obj) : HasFree i X := by
  have r0 : (focus E i).HasReflection (J.obj X) :=
    (r.vertex (K := (lin A).bar) i).reflect _
  obtain ⟨G,b,h⟩ := r0
  have z := free_iff_sums.mp (free_rich r h)
  have img (j : A) : J.h.essImage (G.ob j) := by
    let B := Module.Free.chooseBasis ℚ (i ⟶ j)
    have := H.finite_basis B
    exact sum_image J.h (fun _ => X) _ _ (z j B)
  obtain ⟨F,⟨e⟩⟩ := Diag.lift_image q G img
  obtain ⟨u,hu⟩ := (q.bijective X (F.ob i)).surjective (b ≫ (focus E i).h.map e.inv)
  refine ⟨F,u,Free.of_post J q (free_rich r ?_)⟩
  rw [hu]
  exact h.transport e.symm

theorem HasCofree.descend (i : A) (X : D.Obj) : HasCofree i X := by
  have r0 : (focus E i).HasCoreflection (J.obj X) :=
    (r.vertex (K := (lin A).bar) i).coreflect _
  obtain ⟨G,b,h⟩ := r0
  have z := cofree_iff_prods.mp (cofree_rich r h)
  have img (j : A) : J.h.essImage (G.ob j) := by
    let B := Module.Free.chooseBasis ℚ (j ⟶ i)
    have := H.finite_basis B
    exact prod_image J.h (fun _ => X) _ _ (z j B)
  obtain ⟨F,⟨e⟩⟩ := Diag.lift_image q G img
  obtain ⟨v,hv⟩ := (q.bijective (F.ob i) X).surjective ((focus E i).h.map e.hom ≫ b)
  refine ⟨F,v,Cofree.of_post J q (cofree_rich r ?_)⟩
  rw [hv]
  exact h.transport e

end lin
end OAI.NumberTheory.Langlands.DG
