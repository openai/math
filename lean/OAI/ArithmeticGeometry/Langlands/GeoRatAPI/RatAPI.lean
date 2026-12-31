module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT

/-!
# Geometricity over the rationals

Testing at one localization chosen by the user.

-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

class GeoRatAPI [PeriodRings] : Prop where
  geometric_iff {p : ℕ} [Fact p.Prime] (e : ClosureHom ℚ ℚ_[p])
      (X : FRep (QpBar p) (AbsGal ℚ)) :
    X.Geometric ↔
    X.IsContinuous ∧ X.FinitelyRamified ∧ (X.galRes e).DRAdmissible (.id _)
  effective_iff {p : ℕ} [Fact p.Prime] (e : ClosureHom ℚ ℚ_[p])
      {X : FRep (QpBar p) (AbsGal ℚ)} (h : X.Geometric) :
    X.Effective ↔ (X.galRes e).DdRFil (.id _) 1 = ⊥

end OAI.ArithmeticGeometry.Langlands
