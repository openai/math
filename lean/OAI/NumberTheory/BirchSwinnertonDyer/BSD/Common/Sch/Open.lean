module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OpenImpl

/-!
# Compactification of smooth curves
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Sch

theorem exists_compactification {K : Type} [Field K] [IsAlgClosed K]
    (X : Sch K)
    (smooth : SmoothOfRelativeDimension 1 X.scheme.hom)
    (sep : IsSeparated X.scheme.hom)
    (qc : QuasiCompact X.scheme.hom)
    (conn : ConnectedSpace X.scheme.left) :
    ∃ (B : Curve K) (j : X ⟶ B.toSch), IsOpenImmersion j.scheme.left := by
  exact exists_compactification_impl X smooth sep qc conn

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
