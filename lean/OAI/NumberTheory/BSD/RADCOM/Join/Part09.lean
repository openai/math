module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepKeep
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Arc
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Criterion
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Gain
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Panel
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Quota
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Series
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Slice
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Wing
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Assembly
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Construction
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Theorem
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.InputTask
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.E.KD
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Kernel
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.WidthAPI
public import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Language
public import OAI.NumberTheory.BSD.RADCOM.Hub.Positive.Signature
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NTheory
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Return
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.C02.Keep
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.DiagProof
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Pin
import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Accounts
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.ArcProof
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Bridge
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Forcing
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Geometry
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.PanelProof
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Subdivide
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Thin
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Service
import OAI.NumberTheory.BSD.RADCOM.C04.FA.AssemblyProof
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvideHarvest
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetFinish
import OAI.NumberTheory.BSD.RADCOM.C04.Join.ConstructionProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.TransportProof
import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Provide
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.InputProof
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Coherence
import OAI.NumberTheory.BSD.RADCOM.C07.E.KDProof
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.DivLES
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Walls
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Compact
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Saturation
import OAI.NumberTheory.BSD.RADCOM.Hub.Positive.Return
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ConstSpect
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NProof
import OAI.NumberTheory.BSD.RADCOM.Join.Part01
import OAI.NumberTheory.BSD.RADCOM.Join.Part02
import OAI.NumberTheory.BSD.RADCOM.Join.Part06
import OAI.NumberTheory.BSD.RADCOM.Join.Part07
import OAI.NumberTheory.BSD.RADCOM.Join.Part08
import OAI.NumberTheory.BSD.RADCOM.LitMult.Proof

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.KDTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.KDTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.kdTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.ST.UpgradeService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PhasePriceTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RestrictionTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.RestrictionTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.restrictionTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RFTransport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.RTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.KDTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.SlotCompletion :
    @_root_.OAI.NumberTheory.BSD.RADCOM.SlotCompletion :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.slotCompletion
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Harvest :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.harvest
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotCompletion)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Assembly :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.Assembly :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.assembly
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Pacer)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Ripen)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Stitch)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RestrictionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Harvest)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.JetLaw :
    @_root_.OAI.NumberTheory.BSD.RADCOM.JetLaw :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.JetProof.provideJetLaw
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetRowThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RowContact)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RowLocal.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Accounts :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Accounts :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.provideAccounts

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Quota :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Quota :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.provideQuota

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Duo.PanelTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo.PanelTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo.Panel.providePanelTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.ForceTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.ForceTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo.provideForcing
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Accounts)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Quota)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Duo.PanelTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.DuoTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.DuoTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo.provideDuo
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.ForceTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.ArcTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.ArcTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.provideArcTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Kite.ThinGain :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite.ThinGain :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite.provideThinGain
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Accounts)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.ArcTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.ThreePoint :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.ThreePoint :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.provideThreePoint
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Quota)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Kite.ThinGain)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Criterion :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Criterion :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.provideCriterion
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.DuoTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.ThreePoint)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Recovery.Theorem :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Theorem :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Recovery.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Diagonal.Criterion)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ink.PageCompactness :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ink.PageCompactness :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Ink.provideCompactness
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Positive.PositiveLemma.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Positive.PositiveLemma.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Positive.Theory.positiveLemma.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.SatTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.SatTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.provideSaturation
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ComparisonTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HullTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.TrimTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.AliasTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Ink.PageCompactness)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Positive.PositiveLemma.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.ConstSpect.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.ConstSpect.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.provideConstSpect.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Strong.BuildTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Strong.BuildTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Strong.buildTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Envelope.Transports)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.DiagTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Limit.DiagTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.Limit.diagTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Strong.BuildTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.ReturnTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.ReturnTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.provideReturnTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ConstSpect.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ConstSpect.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.DiagTheory.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.Transport :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PacketRF.transport
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.JetLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sep.Keep :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.Keep :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sep.keep
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.Transfer)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Construction :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Construction :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.construction
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.PacketFields)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.HW.AR.RecognitionAPI.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.PairSupply)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Lift.Receive)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Assembly)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Recovery.Theorem)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.SatTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ReturnTheory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.CoordTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RestrictionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BookData.Keep)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.Keep)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.NSatTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.NSatTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.nSatTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.DiagTheory.{0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ReturnTheory.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic :
    @_root_.OAI.NumberTheory.BSD.RADCOM.LitMult.Arithmetic :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.LitMult.arithmetic
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthRank)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.AG.Kernel.DivLES :
    @_root_.OAI.NumberTheory.BSD.RADCOM.AG.Kernel.DivLES :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.AG.Kernel.divLES

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthKernel :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.WidthKernel :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Curve.Kernel.widthKernel
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.RR)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.AG.Kernel.DivLES)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C05.CouplingInputTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C05.CouplingInputTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C05.couplingInputTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.UnaryCover)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthKernel)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Curve.WidthRank)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C06.PP.TensorTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C06.PP.TensorTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C06.PP.tensor_theory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.AbelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Builder.Whiskering.Available)
