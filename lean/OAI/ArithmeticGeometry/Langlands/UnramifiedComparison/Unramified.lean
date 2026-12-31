module

public import OAI.NumberTheory.Langlands.FRep.LocalHT
public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.FRep.Unramified

public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

class UnramifiedComparison [PeriodRings] [LocalWDData] : Prop where
  compare {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {p : ℕ} [Fact p.Prime] (hp : (resChar K).val = p)
      {X : FRep (QpBar p) (AbsGal K)}
      (hc : X.IsContinuous) (hu : X.Unramified) :
      X.LocalGeometric ∧
      (∀ τ, X.localHT τ = Multiset.replicate X.dim 0) ∧
      X.localWD.r.Iso (X.comp (LocalWeil.toGalois K).toMonoidHom) ∧ X.localWD.N = 0

end OAI.ArithmeticGeometry.Langlands
