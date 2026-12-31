module

public import OAI.NumberTheory.Langlands.ED.Mix.API.MixAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureFairAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ProvisionAPI

namespace OAI.NumberTheory.Langlands.ED.Mix

open FundamentalCurve

public theorem api [Division] [Division.Laws] [PencilExtension.{0}] :
    API := by
  have := SetupPricesAPI.proof
  have := ProvisionAPI.proof
  have := fairAPI
  constructor
  intro G _ _ _ _ _ L I U _ R _ P t S p s m l h hs cl d e _ _ x y X v c w g hg
    A ha slot Y B hb ref a cont moved
  exact FairAPI.pairing (h.provision cl) hs x y X v c w hg ha slot hb ref cont moved

end OAI.NumberTheory.Langlands.ED.Mix
