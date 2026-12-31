module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Depot.API
public import OAI.NumberTheory.Langlands.ED.CoreExtension
public import OAI.NumberTheory.Langlands.ED.Division.UnaryPencil
import OAI.CategoryTheory.Langlands.Closure
import OAI.CategoryTheory.Langlands.DensityClosure
import OAI.Logic.Langlands.RealizationClosure
import OAI.NumberTheory.Langlands.ED.StandardCode.CodeClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Censor
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.CrossResult
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.DisplayAPI.DisplayClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.DuplexProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LoftAPI.LoftClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.MaskResult
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Passage
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.ReelProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.ShellExist
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.SleeveResult
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.VistaProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Winder
import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Result
import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.RankUpperClosureUniversal
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.ReactorClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Closure

/-! Downstream alignment: powering on `Depot`. Pulls in alignment prerequisites. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open CategoryTheory.Langlands

open ED

set_option autoImplicit false

open scoped StandardCode
attribute [local instance]
  DisplayAPI.proved
  shellAPI LoftAPI.proved
  exRegAPI RankUpper.universalAPI censorAPI massTheory reelAPI
  Reactor.reactorAPI Hull.hullAPI Hull.Cross.geoAPI
  maskKit coatAPI Salary.payday loomAPI
  Gram.frameAPI crossingAPI echoAPI vistaAPI

theorem Depot.proved
    [Serre.Available.{0}]
    [Division] [Division.Laws] [PencilExtension.{0}] [CoreAPI.{0}]
    [Division.UnaryPencil]
    [TorsionData] [Code.Phases] [Code.Compatible] [TorsionLaws] [Code.PhaseLaws] [Code.UnaryLaws] :
    Depot := by
  exact passage

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
