module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Test

/-!
# Effacement prescriptions
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers

open Common
open BSDSpec.Laurent.Layers

theorem tableau_claims {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} (two : Provision.HasTwo S) (r : Ref K) :
    Provision.Claims two r := by
  exact tableau_claims_impl two r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
