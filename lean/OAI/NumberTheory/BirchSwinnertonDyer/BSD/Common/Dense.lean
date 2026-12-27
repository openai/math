module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl.Descent

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Filter

/-- Weak Chebotarev in every number field. -/
theorem dense_arithFrob {K : Type} [Field K] [NumberField K] [Places K]
    {S : Set (FPlace K)} (hS : S ∈ cofinite) :
    Dense {g : GalAbs K | ∃ v ∈ S, ∃ σ, g = σ * v.arithFrob * σ⁻¹} := by
  exact BSDSpec.Trace.Transfer.Impl.dense hS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
