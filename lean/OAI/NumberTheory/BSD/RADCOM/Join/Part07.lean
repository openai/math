module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Cast
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Compact
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Keep
public import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Stencil
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.CastGoal
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCasting
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCatService
public import OAI.NumberTheory.BSD.RADCOM.C02.SepKeep
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Spec
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Transport
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Calibrate
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Receive
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ReceiveComponent
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Base
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Services
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Signature
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.AbelUpTo
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.GenericSpec
public import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Signature
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Casting
import OAI.NumberTheory.BSD.RADCOM.C02.Book.LimitBook
import OAI.NumberTheory.BSD.RADCOM.C02.Book.TransportBook
import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Decode
import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Ink
import OAI.NumberTheory.BSD.RADCOM.C02.Keep
import OAI.NumberTheory.BSD.RADCOM.C02.SepMap
import OAI.NumberTheory.BSD.RADCOM.C02.SepNeutral
import OAI.NumberTheory.BSD.RADCOM.C02.SepUP
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.SpecProof
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.ChartTheory
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Move
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.ArrowProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Assembly
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.CutProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FormComplete
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FractionProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceProof
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CalibrateProof
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheoryProof
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CastRx
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ReceiveProof
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.UpToService
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.BaseChange
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Conclusion
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Inputs
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Generic
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Lift
import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Realize
import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Trim
import OAI.NumberTheory.BSD.RADCOM.Join.Part01
import OAI.NumberTheory.BSD.RADCOM.Join.Part02
import OAI.NumberTheory.BSD.RADCOM.Join.Part06

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C03.Casting.SpecTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C03.Casting.SpecTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C03.Casting.specTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Graph.DecodeStencil :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Graph.DecodeStencil :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Graph.decode

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Graph.CastGoal :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Graph.CastGoal :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Graph.castGoal
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C03.Casting.SpecTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Graph.DecodeStencil)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.CalibrateLit :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.CalibrateLit :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.calibrateLit

public theorem OAI.NumberTheory.BSD.RADCOM.Join.BookData.Casting :
    @_root_.OAI.NumberTheory.BSD.RADCOM.BookData.Casting :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.BookData.casting
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RecognitionAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.StrikeAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sep.Casting :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.Casting :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.casting_proof
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RecognitionAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.CutAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.ScoreAPI.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Lift.ReceiveComponent :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Lift.ReceiveComponent :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Lift.receiveComponent_service
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C03.Casting.Theory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C03.Casting.SpecTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Graph.CastGoal)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.CalibrateLit)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BookData.Casting)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.Casting)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RescaleAPI.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.CoordTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.CoordTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.coordTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sheet.AbelUpToTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sheet.AbelUpToTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sheet.abelUpToTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.AbelTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.GenericViaTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.GenericViaTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.genericViaTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.AbelUpToTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Carpet.SimulationTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Envelope.Transports :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Envelope.Transports :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Envelope.transports
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.AbelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Strictifier)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.ComparisonTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.ComparisonTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Comparison.theory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.GenericViaTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Envelope.Transports)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Alias.Reflection :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Alias.Reflection :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Alias.reflection

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Alias.Base :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Alias.Base :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Alias.provideBase
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Strictifier)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.FreeReplacement)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Alias.Reflection)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Alias.Spectators :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Alias.Spectators :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Alias.spectators

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.AliasTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.AliasTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Alias.provideAliasTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ComparisonTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Strictifier)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Alias.Base)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Alias.Reflection)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Alias.Spectators)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.HullTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.HullTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.provide_hull
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Carpet.RealizationTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ComparisonTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Alias.Reflection)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.WeakTrimTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.WeakTrimTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.provide_weakTrim
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HullTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ComparisonTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.TrimTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.TrimTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.provideTrim
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.AliasTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.WeakTrimTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.FractionTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.FractionTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.fractionTheory.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.CutTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.CutTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.cutTheory.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.ArrowTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.ArrowTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.ArrowProofs.arrowTheory.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.PlaceTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.PlaceTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.PlaceProofs.placeTheory.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.FormTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.FormTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.formTheory.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.ChartTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.chartTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Limit.Theory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Limit.theory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.FractionTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.CutTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.ArrowTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.PlaceTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ultra.FormTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Envelope.Available)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.FreeReplacement)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sep.Transfer :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.Transfer :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.transfer_proof

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sep.UPTransfer.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.UPTransfer.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.upTransfer_proof.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sep.LimitKeep.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.LimitKeep.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.keepLimit.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.Transfer)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.UPTransfer.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.BookData.Compact.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.BookData.Compact.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.BookData.compact.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.StrikeAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.BookData.Keep :
    @_root_.OAI.NumberTheory.BSD.RADCOM.BookData.Keep :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.BookData.keep

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Lift.Receive :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Lift.Receive :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Lift.receive_service
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Lift.ReceiveComponent)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.CoordTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.TrimTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.LimitKeep.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BookData.Compact.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BookData.Keep)
