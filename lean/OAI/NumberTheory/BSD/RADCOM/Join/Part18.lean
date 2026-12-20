module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimitService
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Pad
public import OAI.NumberTheory.BSD.RADCOM.C11.BToC
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vertical
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Program
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Stage
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.CallsSig
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.LimitSig
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.SheetSig
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.API
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecService
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.LimitService
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.SplitService
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.CatService
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.GradeService
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.RealService
public import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Service
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShift
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Prefix
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Interval
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Product
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Cover
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
public import OAI.NumberTheory.BSD.RADCOM.Join.Part01
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimitProvider
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Padding
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Root
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Sequence
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vert.Seal
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vert.Step
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Launch.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Sell
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Calls
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Limit
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Sheet
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Assign.Main
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.APIPf
import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Limit
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Split
import OAI.NumberTheory.BSD.RADCOM.C11.Power.CatProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Power.GradeProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Power.RealProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Provider
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShiftProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.IntervalProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Post.Lift
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.PrefixProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Product.Theorem
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Gauge
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathProvider
import OAI.NumberTheory.BSD.RADCOM.Join.Part06
import OAI.NumberTheory.BSD.RADCOM.Join.Part07
import OAI.NumberTheory.BSD.RADCOM.Join.Part11
import OAI.NumberTheory.BSD.RADCOM.Join.Part12
import OAI.NumberTheory.BSD.RADCOM.Join.Part16
import OAI.NumberTheory.BSD.RADCOM.Join.Part17

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.CAL.Planes :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CAL.Planes :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CAL.planes
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.SectionBasic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.CAL.Supply)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.FrameBridge.Extraction.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.DeltaCalls :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.DeltaCalls :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Grid.provide_deltaCalls
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.SurfaceTheorem)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.DeltaQuad)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.SectionBasic)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.PrefixCell :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.PrefixCell :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.prefixCell
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Clamp)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.SectionProduct :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.SectionProduct :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.sectionProduct
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11EC.CodeFacts)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.DeltaQuad)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.DeltaCalls)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Clamp)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.PrefixCell)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.CAL.Products :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CAL.Products :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CAL.products
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.SectionBasic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.SectionProduct)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.CAL.Market.Closing :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CAL.Market.Closing :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CAL.Market.closing

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11EC.PathFacts :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11EC.PathFacts :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11EC.provide_pathFacts
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.AG.Cohigher)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.ThetaPositive)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.RR)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryRR)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Unary)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetDivision)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11EC.CoverFacts :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11EC.CoverFacts :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11EC.coverFacts
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Unary)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryDeck)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11EC.PathFacts)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.SectionInterval :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.SectionInterval :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.sectionInterval
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Clamp)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11EC.CodeFacts)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.DeltaQuad)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.DeltaCalls)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.Projection.Service :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Projection.Service :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Projection.initialGauge
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11EC.CodeFacts)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11EC.PathFacts)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11EC.CoverFacts)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.SectionInterval)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.CAL.Launch :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CAL.Launch :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CAL.launch
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.SectionBasic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Projection.Service)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.AtoB :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.AtoB :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CAL.calibrated
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.CAL.Planes)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.CAL.Products)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.CAL.Market.Closing)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.CAL.Launch)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.SectionBasic)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.PowerService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.PowerService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.powerService

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.PowerGradeService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.PowerGradeService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.powerGradeService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Chart.FreeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Deg.CompareSheet :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Deg.CompareSheet :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Deg.provideCompareSheet
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Deg.CompareGrade.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.PowerRealService.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.PowerRealService.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.powerRealProvider.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Deg.CompareSheet)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Diag.PadTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.PadTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.Padding.padTheory.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Realize.SplitService.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Realize.SplitService.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Realize.splitService.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.PadTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.Build.SequenceTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Build.SequenceTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Build.sequence
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.PowerService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.PowerGradeService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Energy.GradedEI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.PowerRealService.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Realize.SplitService.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Deg.MatrixLimitService.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Deg.MatrixLimitService.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Deg.matrixLimitService.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.VerticalTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.VerticalTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Plane.verticalTask
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Deg.MatrixLimitService.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Deg.CompareCalls.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Deg.CompareCalls.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Deg.provideCompareCalls.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Deg.CompareLimit :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Deg.CompareLimit :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Deg.compareLimit_service
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Deg.CompareCalls.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Realize.PadLimitService.{jv0, jv1} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Realize.PadLimitService.{jv0, jv1} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Realize.Pad.padLimitService.{jv0, jv1}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv1})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.FlatTheory.{jv0, jv1, jv1})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.Build.HorizontalTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Build.HorizontalTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Build.horizontal
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Deg.CompareLimit)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.FlatTheory.{0, (0 + 1), (0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Realize.PadLimitService.{0, (0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.Build.SealTask :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Build.SealTask :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Build.sealTask

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.BToC :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.BToC :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Build.bToC
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Build.SequenceTask)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.VerticalTask)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Build.HorizontalTask)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Build.SealTask)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.GradeStepTheorem :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.GradeStepTheorem :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.gradeStep_service

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.CoupledPlane.API :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CoupledPlane.API :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.CoupledPlane.api

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.AssignTheorem :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.AssignTheorem :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.assign_theorem
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.PowerService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.CoupledPlane.API)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Label.ColumnShift.API :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Label.ColumnShift.API :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Label.ColumnShift.proof
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Chart.FreeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.GaugeOp.SecService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp.SecService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp.secService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11EC.PathFacts)
