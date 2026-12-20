module
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten
public import OAI.NumberTheory.BSD.RADCOM.C09.Spine
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Calib.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Word
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Theory
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Steps
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.CollageTask
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Inking
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.MakeBatch
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.MakeLens
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Platen
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Portfolio
public import OAI.NumberTheory.BSD.RADCOM.C10.Spectator.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Service
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Flat
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Outer
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.Join.Part01
import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Service
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Service
import OAI.NumberTheory.BSD.RADCOM.C09.Stage
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomService
import OAI.NumberTheory.BSD.RADCOM.C10.Bank.Portfolio
import OAI.NumberTheory.BSD.RADCOM.C10.Calib.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Total
import OAI.NumberTheory.BSD.RADCOM.C10.First.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.First.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Tower
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Harness
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Limit
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Platen
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Diamond
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Assemble
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Moment
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Recovery
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Freeze
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Recovery
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Return
import OAI.NumberTheory.BSD.RADCOM.C10.Site.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.FinalLens
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Projection
import OAI.NumberTheory.BSD.RADCOM.C10.Spectator.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Endpoint
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Decouple
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Polar
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.FlatProof.Service
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.OuterProof
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Service
import OAI.NumberTheory.BSD.RADCOM.Join.Part07
import OAI.NumberTheory.BSD.RADCOM.Join.Part08
import OAI.NumberTheory.BSD.RADCOM.Join.Part15

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.Calib.Service :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Calib.Service :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Calib.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Sweep.Service)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.Room.Service :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Room.Service :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Room.service
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Room.LeafService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Calib.Service)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C09.Spine :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C09.Spine
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C09.stage
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PhasePriceTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PriceTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.CollisionThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C09.Energy.AnalyticInput)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C09.Energy.Statement.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C09.Weaver.Service)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C09.Sky.LawService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C09.Sky.MatrixService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Room.Service)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.KernelService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.KernelService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Kernel.service
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Sweep.Service)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.PPTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.PPTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.PP.theory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.Room.SignalStep :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Room.SignalStep :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Room.signalStep
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.Room.RecoveryStep :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Room.RecoveryStep :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Room.recoveryStep

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.QueryService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.QueryService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.queryService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.KernelService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.PPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Room.SignalStep)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Room.RecoveryStep)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.RotorService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.RotorService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Wing.rotorService

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.FirstVarService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.FirstVarService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.firstVarService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.RotorService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.ReturnService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.ReturnService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.returnService

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.WingLiftService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.WingLiftService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.wingLiftService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.RotorService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.FreezeService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.FreezeService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.freezeService

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.RecoveryService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.RecoveryService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.recoveryService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.FreezeService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.EndpointService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.EndpointService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.endpointService

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.VarService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.VarService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.varService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.ReturnService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.EndpointService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.SitesService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.SitesService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Isle.provideSites

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.Pack.Theory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.Pack.theory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Diag.OuterTheorem.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.OuterTheorem.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.outerTheorem.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.FlattenTheory.{jv0, jv1, jv2} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Limit.FlattenTheory.{jv0, jv1, jv2} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Limit.FlattenProof.flattenTheory.{jv0, jv1, jv2}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{jv2})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Diag.SlideTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.SlideTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.provideSlide.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.BareTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.BareProof.bareTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.SlideTheory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.MakeLens :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.MakeLens :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.makeLens
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.QueryService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.FlattenTheory.{0, 0, 0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.Inking :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Inking :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.inking
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.HasCollages :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.HasCollages :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.hasCollages

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.MakeBatch :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.MakeBatch :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.makeBatch
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Inking)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.HasCollages)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.Geo.HasTowers :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Geo.HasTowers :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Geo.Seed.hasTowers

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.HasPortfolios :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.HasPortfolios :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.hasPortfolios
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.Geo.HasTowers)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Diag.FlatTheory.{jv0, jv1, jv2} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.FlatTheory.{jv0, jv1, jv2} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.flatTheory.{jv0, jv1, jv2}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv1})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv2})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.Harness.Theory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Harness.Theory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.harnessTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.SpectatorService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.SpectatorService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Spectator.service

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C10.Platen :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C10.Platen :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C10.platen
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C10.SpectatorService)
