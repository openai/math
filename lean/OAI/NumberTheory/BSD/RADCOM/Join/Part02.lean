module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Service
public import OAI.NumberTheory.BSD.RADCOM.C02.LiftAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.ProductiveService
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Service
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Launch
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Transfer
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Required
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Catalog
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Found
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Launch
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowSpec
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandJets
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Rows
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Band
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandAPI
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import OAI.NumberTheory.HeckeWeil.AR.TraSun
public import OAI.NumberTheory.HeckeWeil.AR.Transfer
public import OAI.NumberTheory.HeckeWeil.EN.IntegralAPI
public import OAI.NumberTheory.HeckeWeil.G.Reset
public import OAI.NumberTheory.HeckeWeil.T.API
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Prism
import OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Focus
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Stable
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Sources
import OAI.NumberTheory.BSD.RADCOM.C02.Produce
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Preserve
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitProvider
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchProof
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.TransferProof
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Proof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.CatalogProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.FoundProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.LaunchProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowsProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.StackProof
import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandStack
import OAI.NumberTheory.BSD.RADCOM.EC.Local.RowProof
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandBasis
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandProof
import OAI.NumberTheory.BSD.RADCOM.Join.Part01
import OAI.NumberTheory.HeckeWeil.AR.CutProof
import OAI.NumberTheory.HeckeWeil.AR.Displ
import OAI.NumberTheory.HeckeWeil.AR.RescaleCost
import OAI.NumberTheory.HeckeWeil.AR.ScoreProof
import OAI.NumberTheory.HeckeWeil.AR.Transverse
import OAI.NumberTheory.HeckeWeil.EN.ProveIntegral
import OAI.NumberTheory.HeckeWeil.G.ResetProof
import OAI.NumberTheory.HeckeWeil.T.Proof
import OAI.NumberTheory.RankCircuits.Place.Complete

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Find.Search.Required :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Search.Required :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Search.required

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Find.Catalog :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Catalog :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Find.generatorCatalog

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Find.Launch :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Launch :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Find.launch
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.AngleAPI.{(0 + 1), 0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Bins)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Find.FoundAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Find.FoundAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Find.foundAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Navigate)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Advance)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Bins)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Search.Required)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Orders)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Catalog)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Launch)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Lift.Transfer :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Lift.Transfer :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Lift.provide_transfer

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.CutAPI.{jv0} :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.CutAPI.{jv0} :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.cutAPI.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.BandAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.BandAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.Lattes.api

public theorem OAI.NumberTheory.BSD.RADCOM.Join.BandBasis :
    @_root_.OAI.NumberTheory.BSD.RADCOM.BandBasis :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.BandChange.basis
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.BandStack :
    @_root_.OAI.NumberTheory.BSD.RADCOM.BandStack :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.bandStack
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Unary)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetDivision)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandBasis)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.JetRowThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.JetRowThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.RowAux.jetRow_service
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandStack)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RowStackThm.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.RowStackThm.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.rowStack.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandStack)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Jet.GeometryAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Jet.GeometryAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Jet.geometryAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.CutAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetRowThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RowStackThm.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RowContact :
    @_root_.OAI.NumberTheory.BSD.RADCOM.RowContact :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.rowContact
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandStack)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetDivision)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetRowThm)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.PlaceAPI :
    @_root_.OAI.NumberTheory.RankCircuits.PlaceAPI :=
  @_root_.OAI.NumberTheory.RankCircuits.placeAPI

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Jet.LaunchAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Jet.LaunchAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Jet.launchAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Jet.GeometryAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.AngleAPI.{(0 + 1), 0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.PacketFields)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetRowThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RowContact)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.PlaceAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.Ent.IntegralAPI :
    @_root_.OAI.NumberTheory.HeckeWeil.Ent.IntegralAPI :=
  @_root_.OAI.NumberTheory.HeckeWeil.Ent.ENProof.integralAPI

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.ScoreAPI.{jv0} :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.ScoreAPI.{jv0} :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.scoreAPI.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.DisplAPI.{jv0} :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.DisplAPI.{jv0} :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.displAPI.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Witt.DigitAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.DigitAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.digitAPI

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.PrismAPI :
    @_root_.OAI.NumberTheory.RankCircuits.PrismAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rostrum.prism

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Witt.BoxAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.BoxAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Witt.boxAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Witt.DigitAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RankCircuits.PrismAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RescaleAPI.{jv0} :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.RescaleAPI.{jv0} :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.rescaleAPI.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.G.ResetAPI :
    @_root_.OAI.NumberTheory.HeckeWeil.G.ResetAPI :=
  @_root_.OAI.NumberTheory.HeckeWeil.G.resetAPI

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.TransverseAPI.{jv0} :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.TransverseAPI.{jv0} :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.transverseAPI.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Graph.Service :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Graph.Service :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Graph.service_proof

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C02.WindowsService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C02.WindowsService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C02.provideWindows

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C02.LiftAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C02.LiftAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RescaleAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.G.ResetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.TransverseAPI.{(0 + 1)}) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Focus.api
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RescaleAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.G.ResetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.TransverseAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RecognitionAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.CutAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.ScoreAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.StrikeAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.DisplAPI.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C02.ProductiveService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C02.ProductiveService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C02.produce
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RescaleAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.G.ResetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.TransverseAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Graph.Service)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C02.WindowsService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C02.LiftAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.T.API :
    @_root_.OAI.NumberTheory.HeckeWeil.T.API :=
  @_root_.OAI.NumberTheory.HeckeWeil.T.api

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.T.GetsAPI :
    @_root_.OAI.NumberTheory.HeckeWeil.T.GetsAPI :=
  @_root_.OAI.NumberTheory.HeckeWeil.T.API.toGetsAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.API)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.T.WidthAPI :
    @_root_.OAI.NumberTheory.HeckeWeil.T.WidthAPI :=
  @_root_.OAI.NumberTheory.HeckeWeil.T.API.toWidthAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.API)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.T.ScoreAPI :
    @_root_.OAI.NumberTheory.HeckeWeil.T.ScoreAPI :=
  @_root_.OAI.NumberTheory.HeckeWeil.T.API.toScoreAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.T.API)
