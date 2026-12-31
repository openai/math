module

public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.LocalWeil.MapDegree

/-! Convenient restriction compatibility of WD realization. -/

public section

namespace OAI.NumberTheory.Langlands.FRep.LocalGeometric

open Langlands

open Langlands.LocalWeil

variable [LocalWDData] [PeriodRings]
variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [LocalWDAt K p] {X : FRep (QpBar p) (AbsGal K)} (hX : X.LocalGeometric)

include hX

theorem localWD_galRes (f : ClosureHom K L) (hf : Isometry f.base) :
    (X.galRes f).localWD.Iso (X.localWD.comp _ (compatible_map f hf.continuous)) :=
  hX.localWD_galRes' f hf _ _ (toGalois_map f hf.continuous)

theorem localWD_galRes_of_continuous (f : ClosureHom K L) (hf : Continuous f.base) :
    (X.galRes f).localWD.Iso (X.localWD.comp _ (compatible_map f hf)) :=
  hX.localWD_galRes f (f.base.isometry_of_continuous_local hf)

end OAI.NumberTheory.Langlands.FRep.LocalGeometric
