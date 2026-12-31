module

public import OAI.NumberTheory.Langlands.DG.LinDescend
public import OAI.NumberTheory.Langlands.DG.ArityShrink

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory _root_.OAI.NumberTheory.Langlands.DG.Left
namespace lin

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
variable {i : A} {D : DGCat} {F : Enh (lin A) D} {X : D.Obj}
variable {u : X ⟶ F.ob i} {v : F.ob i ⟶ X}
variable [Stable D] (H : Proper A)

include H

theorem Free.reflects (t : Free F i X u) : (focus D i).Reflects (Y := F) u := by
  intro G
  obtain ⟨C,h,J,f,g,x,q,rfl,rfl,rfl⟩ := Diag.factor_point F G X
  obtain ⟨w,rfl⟩ := (q.bijective x (f.ob i)).surjective u
  apply (Diag.left_post q f w g (i := (i : (lin A).bar.Obj))).mpr
  have s : Free f i x w := Free.of_post J q t
  exact s.descend H C.J C.J_qff (rich_vec.diag _) g

theorem Cofree.coreflects (t : Cofree F i X v) : (focus D i).Coreflects (Y := F) v := by
  intro G
  obtain ⟨C,h,J,f,g,x,q,rfl,rfl,rfl⟩ := Diag.factor_point F G X
  obtain ⟨w,rfl⟩ := (q.bijective (f.ob i) x).surjective v
  apply (Diag.right_post q f w g (i := (i : (lin A).bar.Obj))).mpr
  have s : Cofree f i x w := Cofree.of_post J q t
  exact s.descend H C.J C.J_qff (rich_vec.diag _) g

theorem hasFree (i : A) (X : D.Obj) : HasFree i X := by
  obtain ⟨C,_,J,x,_,rfl⟩ := D.factor_point X
  exact HasFree.post H J (HasFree.descend H C.J C.J_qff (rich_vec.diag _) i x)

theorem hasCofree (i : A) (X : D.Obj) : HasCofree i X := by
  obtain ⟨C,_,J,x,_,rfl⟩ := D.factor_point X
  exact HasCofree.post H J (HasCofree.descend H C.J C.J_qff (rich_vec.diag _) i x)

end lin

theorem vertexLawProof : VertexLaw where
  exists_free h := lin.hasFree h
  exists_cofree h := lin.hasCofree h
  bijective h := by intros; exact lin.Free.reflects h ‹_› _
  bijective_cofree h := by intros; exact lin.Cofree.coreflects h ‹_› _

end OAI.NumberTheory.Langlands.DG
