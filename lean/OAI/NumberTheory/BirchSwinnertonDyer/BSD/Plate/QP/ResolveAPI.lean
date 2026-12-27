module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

variable {k : Type} [Field k] [CharZero k]

/-- Compactification with SNC boundary, extending prescribed morphisms into
projective objects. We may also prescribe extra boundary cuts on the interior;
these extend so as still to have SNC jointly with the boundary at infinity. -/
theorem QP.exists_snc_with (U : QP k) (E : Boundary U)
    {I : Type} [Finite I] {Y : I → QP k}
    (f : ∀ i, U ⟶ Y i) (h : ∀ i, (Y i).Proj) :
    ∃ (X : QP k) (_ : X.Proj) (D : Boundary X) (j : U ⟶ X), D.Complement j ∧
      (∀ i, ∃ g : X ⟶ Y i, j ≫ g = f i) ∧
      ∃ C : E.I → Cut X.space, Cross (Cut.join D.cut C) ∧
        ∀ i, Nonempty (((C i).pull j.hom).Iso (E.cut i)) := by
  exact Resolve.main U E f h

theorem QP.exists_snc (U : QP k) {I : Type} [Finite I] {Y : I → QP k}
    (f : ∀ i, U ⟶ Y i) (h : ∀ i, (Y i).Proj) :
    ∃ (X : QP k) (_ : X.Proj) (D : Boundary X) (j : U ⟶ X), D.Complement j ∧
      ∀ i, ∃ g : X ⟶ Y i, j ≫ g = f i := by
  obtain ⟨X,p,D,j,e,g,-⟩ := U.exists_snc_with (.none U) f h
  exact ⟨X,p,D,j,e,g⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
