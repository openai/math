module
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal
public import OAI.NumberTheory.BSD.RADCOM.C12.Stage
public import OAI.NumberTheory.BSD.RADCOM.C13.BankTask
public import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.Seed
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Theory
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.PixelService
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.TransferService
public import OAI.NumberTheory.BSD.RADCOM.C13.CenterDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.EnergyDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.ExpansionDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.JointService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.PairingService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.SingleService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deck
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Scene
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Seeds
public import OAI.NumberTheory.BSD.RADCOM.C13.MatchDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Route
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Defs
public import OAI.NumberTheory.BSD.RADCOM.Join.Part01
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core
public import OAI.NumberTheory.BSD.RADCOM.Mix.Displace
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Mix.Marker
public import OAI.NumberTheory.BSD.RADCOM.Mix.PacketAPI
public import OAI.NumberTheory.BSD.RADCOM.Mix.TransferAPI
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal.Calibration
import OAI.NumberTheory.BSD.RADCOM.C12.StageProof
import OAI.NumberTheory.BSD.RADCOM.C13.Bank.Proof
import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Comparison
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Form
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.PixelValues
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Transfer
import OAI.NumberTheory.BSD.RADCOM.C13.Center.Service
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Energy
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Joint
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Quadratic
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Rule
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Single
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Tensor
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deck.Relay
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Sow
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Sprout
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Tiles
import OAI.NumberTheory.BSD.RADCOM.C13.Match.Comparison
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Geometry
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Kit
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Mirror
import OAI.NumberTheory.BSD.RADCOM.Join.Part08
import OAI.NumberTheory.BSD.RADCOM.Join.Part09
import OAI.NumberTheory.BSD.RADCOM.Join.Part10
import OAI.NumberTheory.BSD.RADCOM.Join.Part12
import OAI.NumberTheory.BSD.RADCOM.Join.Part13
import OAI.NumberTheory.BSD.RADCOM.Join.Part14
import OAI.NumberTheory.BSD.RADCOM.Join.Part15
import OAI.NumberTheory.BSD.RADCOM.Join.Part16
import OAI.NumberTheory.BSD.RADCOM.Join.Part20
import OAI.NumberTheory.BSD.RADCOM.Mix.Construction
import OAI.NumberTheory.BSD.RADCOM.Mix.DisplaceProof
import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySlope
import OAI.NumberTheory.BSD.RADCOM.Mix.MarkerProof
import OAI.NumberTheory.BSD.RADCOM.Mix.PacketProof
import OAI.NumberTheory.BSD.RADCOM.Mix.TransferProof

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.Stage :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.Stage :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.stage
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.Calibration)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BakeTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.Synthesis)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.ExtensionTheory.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.SeedService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.SeedService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.seedService

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.Construction :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.Construction :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.construction
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Tower.BaseMultAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.WordService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.EnergyService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.EnergyService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.EnergySlope.energyService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Match.Service :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Match.Service :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Match.comparison
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.TransferAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.TransferAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.transferAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Match.Service)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HWallsAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Center.Service :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Center.Service :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Center.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.OpenBank :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.OpenBank :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Opening.openBank
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotAffine)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.RFTransport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Transport)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.Pricing)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PacketRF.RetrofitTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.VerticalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Center.Service)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Match.Service)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sheet.MirrorExists :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sheet.MirrorExists :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Builder.mirrorExists

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Sheet.BackAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Sheet.BackAPI.proved
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.MirrorExists)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.PacketAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.PacketAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.packetAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.MarkerAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.MarkerAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.markerAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HorizontalAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.PacketAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LitMult.Arithmetic)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Mix.DisplaceAPI :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.DisplaceAPI :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Mix.displaceAPI
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Match.Service)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.PacketAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.BackAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Trial.Geometry :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Trial.Geometry :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Trial.geometry
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Cones.LoomTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.PacketAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Mix.DisplaceAPI)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Cube.Deal :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deal :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.DeckBuild.deal
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.TransferService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.TransferService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.transferService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Eul.GramTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Cube.Grading.TilingTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading.TilingTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading.tilingTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PriceTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PhasePriceTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PushThm)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.ProfileTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseV.ProfileTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseV.profileTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Eul.GramTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.MaskTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.Dawn.FormTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.FormTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.formTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.ProfileTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.PECTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.Dawn.ComparisonTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.ComparisonTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.comparisonTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.MarkerAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.HJetAPI)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.Dawn.FormTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.ProfileTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.PixelService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.PixelService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.pixelService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Eul.GramTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.Dawn.DawnTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.DawnTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.dawnTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.ProfileTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.Dawn.FormTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.Dawn.ComparisonTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.PixelService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Cube.Grading.SeedTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading.SeedTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading.seedTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.VMark.JointTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseV.ProfileTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.Dawn.DawnTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Cube.Grading.SproutTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading.SproutTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading.sproutTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PushThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PrSlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.FamilyService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.RuleService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.ruleService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.ExpansionService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.ExpansionService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.expansionService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.RuleService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.EnergyService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.EnergyService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.energyService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.RuleService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.TensorService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.TensorService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.tensorService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Steps)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.RuleService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.SingleService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.SingleService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.singleService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.RuleService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.ExpansionService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.EnergyService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.TensorService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.PairingService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.PairingService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.pairingService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Eul.GramTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.RuleService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.ExpansionService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.EnergyService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.JointService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.JointService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Conservation.jointService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.EnergyService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.ExpansionService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.RuleService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.TensorService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C13.Cube.Grade :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading.grade
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Calibration.TransferService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Cube.Grading.TilingTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Cube.Grading.SeedTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Cube.Grading.SproutTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.SingleService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.PairingService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C13.Conservation.JointService)
