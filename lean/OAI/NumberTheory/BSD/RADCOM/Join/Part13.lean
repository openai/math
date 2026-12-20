module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.AxisImage
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Shorten
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Walls
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Join
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Laws
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.PDClosure
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.SingleClosure
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Game
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.Signature
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Sight
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Stages
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.View
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.JetWeft
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shuttle
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Two
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Word
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.AxisImageProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HWallsProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ShortenProof
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Fresh
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Initial
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Joint
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.AlignProof
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.ClosureProof
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Synthesis
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Stage.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Close
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Compact
import OAI.NumberTheory.BSD.RADCOM.C06.Split.GameFinish
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Keep
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.Assembly
import OAI.NumberTheory.BSD.RADCOM.C06.Split.SightFinish
import OAI.NumberTheory.BSD.RADCOM.C06.Split.ViewFinish
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Assemble
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Finish
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Main
import OAI.NumberTheory.BSD.RADCOM.C07.A.Reed.Provide
import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.B.Two.Reduction
import OAI.NumberTheory.BSD.RADCOM.Join.Part01
import OAI.NumberTheory.BSD.RADCOM.Join.Part02
import OAI.NumberTheory.BSD.RADCOM.Join.Part06
import OAI.NumberTheory.BSD.RADCOM.Join.Part07
import OAI.NumberTheory.BSD.RADCOM.Join.Part08
import OAI.NumberTheory.BSD.RADCOM.Join.Part09
import OAI.NumberTheory.BSD.RADCOM.Join.Part10
import OAI.NumberTheory.BSD.RADCOM.Join.Part12
import OAI.NumberTheory.BSD.RADCOM.Pencil.WordFamily

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.AxisImageAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.AxisImageAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.HFrame.axisImageAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.FrameAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BandBasis)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HFrame.Kit)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthRank)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetDivision)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetRowThm)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.HWallsAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.HWallsAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.hwallsAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.WallGeometry)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallDetTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.HJetAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.hJetAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.WallGeometry)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.AxisImageAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HWallsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.JetShortenAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.JetShortenAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.jetShortenAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HWallsAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Cones.JetAxesThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.JetAxesThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.Reed.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HWallsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.JetShortenAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Cones.ThreadTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.ThreadTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.threadTheory.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Cones.LoomTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.LoomTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.loomTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Pricing)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.JetShortenAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.JetAxesThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.ThreadTheory.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Cones.PairedThm.{jv0, jv1} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.PairedThm.{jv0, jv1} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Cones.pairedThm.{jv0, jv1}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.VMark.PECTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.VMark.Paint.theory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.LoomTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HWallsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.PairedThm.{0, (0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.VMark.TwoPair :
    @_root_.OAI.NumberTheory.BSD.RADCOM.VMark.TwoPair :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.SecondDiff.twoPair
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.LoomTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.PairedThm.{0, (0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Pricing)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Paired.ClearTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.ClearTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.proveClearTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.DiagTheory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ReturnTheory.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Paired.StageTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.StageTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.Stage.proveTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.TwoPair)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.LoomTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.PairedThm.{0, (0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Pricing)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Paired.ClearTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Paired.AntiTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.AntiTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.proveAntiTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HWallsAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.WallDetTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.PairedThm.{0, (0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Paired.Theory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.Theory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Paired.proveTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.NSatTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Paired.Last)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Paired.Play)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Paired.StageTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Paired.AntiTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.BackTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.BackTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.backTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.CompactTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.CompactTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.Round.compactTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.DiagTheory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ReturnTheory.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.GameTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.GameTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.gameTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.BaseTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.BaseTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.baseTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.CompactTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.GameTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.ViewTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.ViewTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.viewTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.GameTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.SightTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.SightTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.sightTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.KeepTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.KeepTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.keepTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.ViewTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.SightTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.RetentionTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.RetentionTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.retentionTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ComparisonTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Carpet.RealizationTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Freshness)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Split.GenTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Split.GenTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.genTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.BackTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.CompactTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.BaseTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.KeepTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.RetentionTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.SplittingTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.SplittingTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Split.splittingTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Split.GenTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.SF.Frame.Theory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.SF.Frame.Theory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.SF.Frame.theory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.SF.Frame.JoinTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.SF.Frame.JoinTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.SF.Frame.joinTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.SF.JointTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.SF.JointTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.SF.jointTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Ori.SingleClosure :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.SingleClosure :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.singleClosure
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Ori.AlignTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.AlignTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.alignTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SF.Frame.Theory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SF.Frame.JoinTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SF.JointTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Ori.SingleClosure)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Ori.PDClosure :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.PDClosure :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.pdClosure
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Pen.WordService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Pen.WordService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Pen.wordService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Ori.SynthesisTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.SynthesisTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Ori.synthesisTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Ori.PDClosure)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.WordService)
