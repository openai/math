module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Codim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Deformation.Deformation

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [CharZero k] {X Y : QP k}

/-- Deformation to normal cone, existence form. We get:
* closed immersion over the affine line to D (smooth family);
  also specifying codimension in case it was given originally;
* restricting over Gₘ to the original immersion times Gₘ;
* restricting at 1 to the original immersion;
* restricting at 0 to a closed immersion to Z, an A¹-homotopy retract.
-/
theorem exists_dnc_full (i : Y ⟶ X) [IsClosedImmersion i.hom.scheme.left] :
    ∃ (D : QP k) (t : D ⟶ ga k) (j : Y.cyl ⟶ D),
      Smooth t.hom.scheme.left ∧ IsClosedImmersion j.hom.scheme.left ∧
      (∀ d, ClosedCodim i d → ClosedCodim j d) ∧ j ≫ t = prodSnd _ _ ∧
      (∃ f : X.prod (gm k) ⟶ D, PB f (prodSnd _ _) t (gmIncl k) ∧
        PB (i.prod (𝟙 _)) (Hom.prod (𝟙 Y) (gmIncl k)) f j) ∧
      (∃ f : X ⟶ D, PB f X.toTrivial t (gaOne k) ∧ PB i Y.atOne f j) ∧
      ∃ (Z : QP k) (g : Z ⟶ D) (h : Y ⟶ Z),
        PB g Z.toTrivial t (gaZero k) ∧ PB h Y.atZero g j ∧
        (∀ d, ClosedCodim i d → ClosedCodim h d) ∧
        ∃ (r : Z ⟶ Y) (u : Z.cyl ⟶ Z),
          h ≫ r = 𝟙 Y ∧ Z.atZero ≫ u = r ≫ h ∧ Z.atOne ≫ u = 𝟙 Z := by
  exact Resolve.Deformation.exists_dnc_full i

/-- Deformation to normal cone, for purity. -/
theorem exists_dnc {i : Y ⟶ X} {d : ℕ} (hi : ClosedCodim i d) :
    ∃ (D : QP k) (j : Y.cyl ⟶ D), ClosedCodim j d ∧
      (∃ f : X ⟶ D, PB i Y.atOne f j) ∧
      ∃ (Z : QP k) (h : Y ⟶ Z), ClosedCodim h d ∧
        (∃ g : Z ⟶ D, PB h Y.atZero g j) ∧
        ∃ r : Z ⟶ Y, h ≫ r = 𝟙 Y := by
  have := hi.closed
  obtain ⟨D,t,j,_,_,a,_,_,⟨f,_,p⟩,Z,g,h,_,q,b,r,_,e,_⟩ := exists_dnc_full i
  exact ⟨D,j,a d hi,⟨f,p⟩,Z,h,b d hi,⟨g,q⟩,r,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
