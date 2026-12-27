module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac.Universal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute

open Common CategoryTheory

/-- Existence and basic properties of the Jacobian, for pointed smooth proper
geometrically integral curves in characteristic zero. -/
theorem exists_jac {K : Type} [Field K] [CharZero K]
    (X : Sch K) [X.IsCurve] (o : X.pts K) :
    ∃ (A : AV K) (j : X ⟶ A.space),
      j.app (.id K) o = (0 : A.pts K) ∧
      A.dim = X.genus ∧
      (∀ (B : AV K) (f : X ⟶ B.space), f.app (.id K) o = (0 : B.pts K) →
        ∃! h : A.Hom B, j ≫ h.space = f) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (i : K →+* L) (x : A.pt i),
        ∃ p : Fin X.genus → X.pt i, (∑ m, (show A.pt i from j.app i (p m))) = x := by
  exact Jac.main_result X o

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute
