module

public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.Local
public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs

/-! WD realization of exterior powers on underlying Weil representations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

class LocalWDExteriorAPI [PeriodRings] [LocalWDData] : Prop where
  localWD_exterior {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric) (n : ℕ) :
    (X.exterior n).localWD.r.Iso (X.localWD.r.exterior n)

namespace FRep.LocalGeometric

export LocalWDExteriorAPI (localWD_exterior)

end FRep.LocalGeometric
end OAI.NumberTheory.Langlands
