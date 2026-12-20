module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Fields
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Evaluate
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Navigate
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Spec
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Axis
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Coh
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.WidthInput
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cover
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Factor
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Inj
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofCover
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofDeck
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofStable
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.RR
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.ST.LogChebot
public import OAI.NumberTheory.EllipticRank.Statement
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import OAI.NumberTheory.HeckeWeil.AR.Present
import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Specialization
import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.AdvanceProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.BinProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.NavigateProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.OrdersProof
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Existence
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RankProof
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Cube
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.PositiveProof
import OAI.NumberTheory.BSD.RADCOM.EC.H.Proof
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.DivisionProof
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Inputs
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Provider
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Finish
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Bridge
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofRR
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofShifts
import OAI.NumberTheory.BSD.RADCOM.ST.ChebotProof
import OAI.NumberTheory.EllipticRank
import OAI.NumberTheory.HeckeWeil.AR.Angle
import OAI.NumberTheory.HeckeWeil.AR.Recognition
import OAI.NumberTheory.HeckeWeil.AR.Strike

public theorem OAI.NumberTheory.BSD.RADCOM.Join.EllipticRank.Upper :
    @_root_.OAI.NumberTheory.EllipticRank.Upper :=
  @_root_.OAI.NumberTheory.EllipticRank.upper

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sheet.UPTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sheet.upTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.EvalTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation.eval

public theorem OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.CubeLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.cubeLaw

public theorem OAI.NumberTheory.BSD.RADCOM.Join.JetDivision :
    @_root_.OAI.NumberTheory.BSD.RADCOM.JetDivision :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.jetDivision

public theorem OAI.NumberTheory.BSD.RADCOM.Join.UnaryDivide :
    @_root_.OAI.NumberTheory.BSD.RADCOM.UnaryDivide :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unaryDivide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetDivision)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Curve.ThetaPositive :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.ThetaPositive :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.thetaPositive

public theorem OAI.NumberTheory.BSD.RADCOM.Join.UnaryRR :
    @_root_.OAI.NumberTheory.BSD.RADCOM.UnaryRR :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unaryRR
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.ThetaPositive)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Unary :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Unary :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unary
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.ThetaPositive)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryRR)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.UnaryFactor :
    @_root_.OAI.NumberTheory.BSD.RADCOM.UnaryFactor :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unaryFactor
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryDivide)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.UnaryCover :
    @_root_.OAI.NumberTheory.BSD.RADCOM.UnaryCover :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unaryCover
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryDivide)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Unary)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryFactor)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.AG.Cohigher :
    @_root_.OAI.NumberTheory.BSD.RADCOM.AG.Cohigher :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.AG.cohigher

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RRAux.Coh :
    @_root_.OAI.NumberTheory.BSD.RADCOM.RRAux.Coh :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.RRAux.cohomology
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.AG.Cohigher)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.UnaryShifts :
    @_root_.OAI.NumberTheory.BSD.RADCOM.UnaryShifts :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unaryShifts
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.ThetaPositive)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.AG.Cohigher)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.UnaryStableInput :
    @_root_.OAI.NumberTheory.BSD.RADCOM.UnaryStableInput :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unaryStableInput
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetDivision)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Unary)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.UnaryStable :
    @_root_.OAI.NumberTheory.BSD.RADCOM.UnaryStable :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unaryStable
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryStableInput)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryCover)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.UnaryCoh :
    @_root_.OAI.NumberTheory.BSD.RADCOM.UnaryCoh :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.unaryCoh
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryShifts)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryCover)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryStable)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Unary)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RRAux.EllInput :
    @_root_.OAI.NumberTheory.BSD.RADCOM.RRAux.EllInput :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.RRAux.elliptic
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.ThetaPositive)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryCover)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryCoh)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RRAux.WidthInput :
    @_root_.OAI.NumberTheory.BSD.RADCOM.RRAux.WidthInput :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.RRAux.widths
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RRAux.DiagInput :
    @_root_.OAI.NumberTheory.BSD.RADCOM.RRAux.DiagInput :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.RRAux.diagonalization

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Curve.RR :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.RR :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.RRAux.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RRAux.Coh)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RRAux.EllInput)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RRAux.WidthInput)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RRAux.DiagInput)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryRR)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthRank :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.WidthRank :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.widthRank
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.RR)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.AG.Cohigher)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Tower.Existence :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Tower.Existence :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Tower.Construction.existence
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryCover)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthRank)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Curve.PacketFields :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.PacketFields :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.packetFields

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RecognitionAPI.{jv0} :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.RecognitionAPI.{jv0} :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.recognitionAPI.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.StrikeAPI :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.StrikeAPI :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.strikeAPI

public theorem OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.AngleAPI.{jv0, jv1} :
    @_root_.OAI.NumberTheory.HeckeWeil.AR.AngleAPI.{jv0, jv1} :=
  @_root_.OAI.NumberTheory.HeckeWeil.AR.instAngleAPI.{jv0, jv1}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.LogChebot :
    @_root_.OAI.NumberTheory.BSD.RADCOM.LogChebot :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.logChebot

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Find.Navigate :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Navigate :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Find.navigate
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.AngleAPI.{(0 + 1), 0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LogChebot)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Find.Bins :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Bins :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Play.bins

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Find.Orders :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Orders :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Play.orders
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Bins)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Find.Advance :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Find.Advance :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Find.advance
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.AngleAPI.{(0 + 1), 0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Bins)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Find.Orders)
