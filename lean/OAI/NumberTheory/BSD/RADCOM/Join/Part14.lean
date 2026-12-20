module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Flat
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
public import OAI.NumberTheory.BSD.RADCOM.C06.Stage
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Unfreeze
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Mean
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.RetroTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Switch
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.CalLaw
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.MaskPEC
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Frame
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Service
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Base
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Task
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.BridgeTask
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Raw
public import OAI.NumberTheory.BSD.RADCOM.C07.D.RigTasks
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Decode
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Separator
public import OAI.NumberTheory.BSD.RADCOM.Join.Part01
import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Specialization
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.StageProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.UnfreezeProof
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Finish
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Mean.Theorem
import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.MaskTheory
import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.Scale
import OAI.NumberTheory.BSD.RADCOM.C07.B.Retrofit.Engine
import OAI.NumberTheory.BSD.RADCOM.C07.B.Switch.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Assembly
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Carry
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Display
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.FrameProof
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Motion
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Price
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rates
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Signal
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.BridgeProof
import OAI.NumberTheory.BSD.RADCOM.C07.C.Triple.Wall
import OAI.NumberTheory.BSD.RADCOM.C07.D.Cal
import OAI.NumberTheory.BSD.RADCOM.C07.D.Loop
import OAI.NumberTheory.BSD.RADCOM.C07.D.Move
import OAI.NumberTheory.BSD.RADCOM.C07.D.RawProof
import OAI.NumberTheory.BSD.RADCOM.C07.D.Read
import OAI.NumberTheory.BSD.RADCOM.C07.D.Realize
import OAI.NumberTheory.BSD.RADCOM.C07.D.Schedule
import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Decoder
import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Separation
import OAI.NumberTheory.BSD.RADCOM.Join.Part08
import OAI.NumberTheory.BSD.RADCOM.Join.Part09
import OAI.NumberTheory.BSD.RADCOM.Join.Part10
import OAI.NumberTheory.BSD.RADCOM.Join.Part12
import OAI.NumberTheory.BSD.RADCOM.Join.Part13

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Ori.Orientation :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.Orientation :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.orientation
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Ori.AlignTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Ori.SynthesisTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Stage :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Stage :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.stage
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.NSatTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C05.CouplingInputTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Service)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.VMarkSeed)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Paired.Theory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SplittingTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Ori.Orientation)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.MotionLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.MotionLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.motionLaw
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.LoomTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FrameLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.FrameLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.frameLaw
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FusionLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.FusionLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.fusionLaw
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FrameLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.LoomTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.DisplayLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.DisplayLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.displayLaw
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FrameLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FusionLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Eul.GramTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Eul.GramTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Eul.gramTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.RatesLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.RatesLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.ratesLaw
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FrameLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FusionLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Eul.GramTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.TwoPair)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.NaturalLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.NaturalLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.naturalLaw
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FrameLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.LoomTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.DisplayLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.SpectralSwitch.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.SpectralSwitch.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Switch.service.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.RetrofitTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.RetrofitTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.RetrofitProof.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Pricing)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Shortening)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.FeeTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.FeeTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.feeTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Cones.CostTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.CostTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.CostProof.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SpectralSwitch.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.RetrofitTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.LoomTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.PairedThm.{0, (0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.FeeTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.PriceLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.PriceLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.priceLaw
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.CostTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.RetrofitTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FrameLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FusionLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.MaskTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseV.MaskTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseV.maskTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.PairedThm.{0, (0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.SignalLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.SignalLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Kit.signalLaw
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.FrameLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.MaskTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Eul.GramTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.BatchService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.BatchService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.batchService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.MotionLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.DisplayLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.RatesLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.NaturalLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.PriceLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Kit.SignalLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Unfreeze :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Unfreeze :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.Transfer.unfreeze
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.MachineTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.SupplyThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.SupplyThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.supplyThm
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.BatchService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C06.Transfer.Unfreeze)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.VMarkSeed)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.BuiltThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.BuiltThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.builtThm

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Decoder :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Decoder :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.provideDecoder

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.ReadThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.ReadThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.readThm
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Decoder)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallDetTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.CalibrationTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseV.CalibrationTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseV.provideCalibrationTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.MaskTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Eul.GramTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.CalibrationThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.CalibrationThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.calibrationThm
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Decoder)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.CalibrationTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.MoveTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.MoveTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.moveTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.BridgeTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.BridgeTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.bridgeTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.LocalTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.LoopThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.LoopThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.loopThm
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Decoder)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.MoveTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.LocalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.BridgeTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Trials.SeparatorThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.SeparatorThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.separation
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PrSlotTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C07.RawThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C07.RawThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Trials.Rig.rawThm
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.SupplyThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.BuiltThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.ReadThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.CalibrationThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.Rig.LoopThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Trials.SeparatorThm)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.EvalFlatTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.EvalFlatTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation.evalFlat
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Braid.HorizontalTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Braid.HorizontalTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Braid.HTriple.horizontalTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HWallsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalFlatTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Braid.BenchTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Braid.BenchTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Braid.benchTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalFlatTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
