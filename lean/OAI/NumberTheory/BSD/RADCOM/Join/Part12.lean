module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.LimitTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Kit
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Outer
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Theorem
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Service
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Service
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Services
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Last
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Play
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Rounds
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Service
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Seed
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.FrameAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.LitAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Deck
public import OAI.NumberTheory.BSD.RADCOM.Join.Part01
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bridge
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Service
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Selection
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Statement
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UL.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.CoreProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.KitProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerProof
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PrepareProof
import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Complete
import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.First
import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Second
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.LastProof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.PlayProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.CashCompact
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Exit
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine.Via
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PromotionProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C07.B.Joint.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.SeedProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.FrameProof
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Horizontal
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Model
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofDeck
import OAI.NumberTheory.BSD.RADCOM.Join.Part02
import OAI.NumberTheory.BSD.RADCOM.Join.Part07
import OAI.NumberTheory.BSD.RADCOM.Join.Part09
import OAI.NumberTheory.BSD.RADCOM.Join.Part10
import OAI.NumberTheory.BSD.RADCOM.Join.Part11
import OAI.NumberTheory.BSD.RADCOM.LitMult.Proof
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Assembly
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Estimate
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.SelectionProof
import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Laws
import OAI.NumberTheory.BSD.RADCOM.Pencil.Steps

public theorem OAI.NumberTheory.BSD.RADCOM.Join.MRP.RecordEstimate :
    @_root_.OAI.NumberTheory.BSD.RADCOM.MRP.RecordEstimate :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.MRP.recordEstimate
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.MRP.Projection.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.MRP.RecordSelection :
    @_root_.OAI.NumberTheory.BSD.RADCOM.MRP.RecordSelection :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.MRP.recordSelection
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.MRP.RecordLaws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.InitialSeed :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.InitialSeed :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.MRP.Initial.initialSeed
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.MRP.Initial.Plotting)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.MRP.Initial.TapeTerms)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Post.Variation)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Post.Appending)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Post.Cultivation)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.MRP.RecordLaws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.MRP.RecordEstimate)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.MRP.RecordSelection)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.WorldGeneration :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.WorldGeneration :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Generation.worldGeneration
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HMat.RegionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallFreezeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PermService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PermService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Permutations.permService

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Preparation :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Preparation
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.preparation
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Iteration)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.Coupling :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.Coupling
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.coupling
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.PairCollapse)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.VolumeCoupling)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Iteration)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.WorldTransport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.GridExtraction)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.GridProduction)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.InitialSeed)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.WorldGeneration)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PermService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Preparation)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.Transfer)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Diagonal.First :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.First
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.first
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallFreezeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.RFUITheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.RFUITheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.rfUITheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotCompletion)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.KDTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RLimitTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.RLimitTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.rLimitTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RestrictionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.RFUITheory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.MachineTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MachineTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.machineTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.DiagTheory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ReturnTheory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.CoordTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RLimitTheory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Pricing)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Promotion :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Promotion :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.promotion
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Supplier)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.Coupling)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Diagonal.First)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.MachineTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Seed :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.seed
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.CashCompact :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.CashCompact
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.cashCompact
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Optimize :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimize :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.optimize
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.MachineTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Seed)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.CashCompact)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Pricing)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Diagonal.Second :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Second
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.second
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallFreezeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Exit :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Exit :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.exit
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.MachineTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Diagonal.Second)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Shortening)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Service :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Service :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.by_rounds
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Promotion)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Optimize)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Exit)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Pen.Steps :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Pen.steps

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Pen.Laws :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Pen.laws
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.VMarkSeed :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.VMarkSeed :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.vMarkSeed
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallDetTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Shortening)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Paired.Last :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.Last :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.proveLast
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Paired.Play :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.Play :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.provePlay
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.UnaryDeck :
    @_root_.OAI.NumberTheory.BSD.RADCOM.UnaryDeck :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unaryDeck
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryShifts)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryCover)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryStable)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Unary)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.FrameAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.FrameAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.proveFrameAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandBasis)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthRank)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryCover)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryDeck)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HFrame.Kit :
    @_root_.OAI.NumberTheory.BSD.RADCOM.HFrame.Kit :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.HFrame.kit
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.FrameAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.HorizontalAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.HFrame.horizontalAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.FrameAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HFrame.Kit)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandBasis)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthRank)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Pencil :
    @_root_.OAI.NumberTheory.BSD.RADCOM.LitMult.Pencil :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.LitKernel.pencil
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthKernel)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Tower.BaseMultAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.LitMult.baseMultAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthRank)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.MarkerAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.HFrame.MarkerProof.markerAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HFrame.Kit)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.FrameAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthRank)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Pencil)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.VMark.JointTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.VMark.jointTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.LitMult.WallGeometry :
    @_root_.OAI.NumberTheory.BSD.RADCOM.LitMult.WallGeometry :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.LitKernel.wallGeometry
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.RR)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.AG.Kernel.DivLES)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Pencil)
