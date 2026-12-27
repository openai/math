module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PuncturedImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.EC

variable {K : Type} [Field K]

/-- The punctured elliptic curve, as a smooth geometrically connected affine curve. -/
theorem exists_punctured (E : EC K) :
    ∃ (X : Sch K) (j : X ⟶ E.space),
      X.IsAffineCurve ∧ IsOpenImmersion j.scheme.left ∧
      ∀ {L : Type} [Field L] (i : K →+* L),
        Set.range (j.app i) = {x : E.pt i | x ≠ 0} := by
  exact exists_punctured_impl E

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
