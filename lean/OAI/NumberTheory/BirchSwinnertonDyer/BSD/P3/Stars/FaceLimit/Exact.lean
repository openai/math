module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.ExactProof

/-!
# Exactness on formal faces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace FaceLimit

variable [Abelian C] {X Y Z : Subtype p ⥤ C}
variable (F : FaceLimit X) (H : FaceLimit Y) (K : FaceLimit Z)

@[simp]
lemma map_zero : F.map H 0 = 0 := by
  ext s; exact H.hom_ext (fun A e => by simp)

lemma map_comp_zero (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) :
    F.map H f ≫ H.map K g = 0 := by
  rw [← map_comp,h,map_zero]

@[simp]
lemma map_add (f g : X ⟶ Y) : F.map H (f + g) = F.map H f + F.map H g := by
  ext s; exact H.hom_ext (fun A e => by simp)


variable [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]

/-- Evaluation is epic, even for a system built only on short stars. -/
theorem epi_proj (hX : Regular X b) (s A) (e : A.val.face = s) :
    Epi (F.proj A e.ge) := by
  exact Proof.epi_proj F hX s A e

/-- Short exact sequences are preserved at a face. -/
theorem isSES_face
    (hX : Regular X b) (hY : Subdivision Y) (hZ : Subdivision Z)
    (s : Finset ι) (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ A, A.val.face = s → IsSES (f.app A) (g.app A)) :
    IsSES ((F.map H f).app s) ((H.map K g).app s) := by
  exact Proof.isSES_face F H K hX hY hZ s f g h


lemma isSES (hX : Regular X b) (hY : Subdivision Y) (hZ : Subdivision Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    IsSES (F.map H f) (H.map K g) :=
  .of_app fun s => F.isSES_face H K hX hY hZ s f g (fun A _ => h.app A)

end FaceLimit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
