module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.LimitTheory
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UL.Atlas

/-!
# RF limit service
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Coh
universe u

public theorem rLimitTheory [RestrictionTheory] [RFUITheory.{u}] :
    RLimitTheory.{u} where
  regular_limit L lines F _ P _ _ :=
    ⟨⟨Limit.package (P := P) (L.hasCovers F lines)⟩⟩

end OAI.NumberTheory.BSD.RADCOM
