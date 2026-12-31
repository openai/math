module

public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.DGCat.FullTri
public import OAI.NumberTheory.Langlands.DG.Linear
import OAI.NumberTheory.Langlands.DG.DGCat.Oct

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

/-! Standard triangle properties. -/

namespace DGCat

variable {C : DGCat} [Stable C] {X Y Z X' Y' Z' : C.Obj}
variable {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ C.S.obj X}
variable {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ C.S.obj X'}

namespace FullTri

theorem rotate (t : C.FullTri f g h) : C.FullTri g h (- C.S.map f) :=
  t.rotate'

theorem of_iso (t : C.FullTri f g h)
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (w₁ : f ≫ b.hom = a.hom ≫ f')
    (w₂ : g ≫ c.hom = b.hom ≫ g')
    (w₃ : h ≫ C.S.map a.hom = c.hom ≫ h') :
    C.FullTri f' g' h' :=
  t.of_iso' a b c w₁ w₂ w₃

theorem complete (t : C.FullTri f g h) (t' : C.FullTri f' g' h')
    (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ f') :
    ∃ c : Z ⟶ Z', g ≫ c = b ≫ g' ∧ h ≫ C.S.map a = c ≫ h' :=
  t.complete' t' a b w

end FullTri

theorem susp_S (C : DGCat) [Stable C] (X : C.Obj) : C.triCat.susp X (C.S.obj X) :=
  Tri.suspension (.refl _)

instance (C : DGCat) [Stable C] (n) : (C.shiftF n).h.IsEquivalence :=
  C.shiftF_equivalence n

end DGCat
end OAI.NumberTheory.Langlands.DG
