module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Theory
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Act
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Form
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Path
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Slide
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Trade
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Weather
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Wind
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxCopy
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxPrice
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Backend
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Pan
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Supply
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Glue
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Match
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Goal
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Factory
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Goal
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Sane
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Density
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.DigitMove
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Fan
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Relay
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Ticket
public import OAI.NumberTheory.HeckeWeil.AR.ProductDispl
public import OAI.NumberTheory.HeckeWeil.AR.Reval
import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Arithmetic
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Double
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Drift
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Economics
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Produce
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Secant
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Sound
import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Tour
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.March
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Value
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Residue
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Launch
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Sources
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.MomentProof
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Realize
import OAI.NumberTheory.BSD.RADCOM.C02.PP.Finish
import OAI.NumberTheory.BSD.RADCOM.C02.Panorama
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Foundry
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.DensityProof
import OAI.NumberTheory.BSD.RADCOM.C02.Slide.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.DigitMove.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Fan.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear.Book
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Slice.Stage
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.TicketBid
import OAI.NumberTheory.BSD.RADCOM.Join.Part02
import OAI.NumberTheory.BSD.RADCOM.Join.Part03
import OAI.NumberTheory.HeckeWeil.AR.ProductProof
import OAI.NumberTheory.HeckeWeil.AR.Revaluation

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.Backend :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.Backend :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.backend
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.BrewService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.Spectrum.WAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.LegacyAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.DigitAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BranchAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Witt.JetForceAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Witt.JetRowAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Dusk.ResidueAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.ResidueAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.Inner.residues
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.CellAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.DigitAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BoxCopyAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.BoxCopyAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.Down.boxCopyService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.DigitAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BranchAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.ResidueAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.PayAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Witt.RowAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Witt.JetRowAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Fan.Density :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Fan.Density :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Fan.density_service

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.Supplied :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.Supplied :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.supplied
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.PrismAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.Spectrum.WAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.Panorama :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.Panorama :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau.panorama
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.PrismAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.Spectrum.WAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.DigitAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BranchAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BoxCopyAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Fan.Density)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.Supplied)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.MarketTheorem :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.MarketTheorem :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.marketTheorem
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.Backend)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.Panorama)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.WeatherAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.WeatherAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.weatherAPI

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.DoubleAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.DoubleAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.doubleAPI

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.WardAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.WardAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.wardAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.WeatherAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.DoubleAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.SecantAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.SecantAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.secantAPI

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.EconomicsAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.EconomicsAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.economics
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.WardAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.SecantAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BoxPriceAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.BoxPriceAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Dusk.Down.boxPriceService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.DigitAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BranchAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BoxCopyAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.SlideAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.SlideAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.slide_provider
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Fan.Density)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.DigitAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BranchAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BoxCopyAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BoxPriceAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.ProduceAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.ProduceAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.produce
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BranchAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.DigitAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.SlideAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.WardAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.TradeAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.TradeAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.tradeProof
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.WardAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.EconomicsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.ProduceAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Charge.Theory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Charge.Theory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Charge.charge

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Stamp.TicketRegularity :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.TicketRegularity :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.ticketRegularity
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.ScoreAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.WidthAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.GetsAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.Delivery :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.Delivery :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.Deliver.delivery
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.ScoreAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.TradeAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Charge.Theory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Stamp.TicketRegularity)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CT.ArithmeticAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CT.ArithmeticAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.CT.arithmeticAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.Theorem)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TPM.LandingTheorem)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Stamp.ColdTransfer)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Rostrum.MarketTheorem)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.Delivery)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.TradeAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Dusk.BranchAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CT.SlideAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RevalAPI.{jv0} :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.RevalAPI.{jv0} :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.revalAPI.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.ProductDisplAPI.{jv0} :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.ProductDisplAPI.{jv0} :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.productDisplAPI.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Moment.Goal :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Moment.Goal :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Moment.momentGoal
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.DisplAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RevalAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.ProductDisplAPI.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PP.Goal :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PP.Goal :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PP.Target.realizes

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Moment.Glue.API :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Moment.Glue.API :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Moment.Glue.api
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Moment.Goal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PP.Goal)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Print.Factory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Print.Factory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Print.Table.factory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.ScoreAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.GetsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.WidthAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Moment.Glue.API)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Print.Goal :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Print.Goal :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Print.printers
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Print.Factory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Moment.Glue.API)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Print.SaneGoal :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Print.SaneGoal :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Print.saneGoal
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Print.Factory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Moment.Glue.API)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Stamp.Shear.Estimate :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.Shear.Estimate :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.Shear.estimate

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Stamp.DigitMove :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.DigitMove :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.Digit.digitMove
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Stamp.Shear.Estimate)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Stamp.FanBound :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.FanBound :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.Fan.bounds

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Stamp.SliceAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.SliceAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Stamp.sliceAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.ScoreAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.WidthAPI)
