module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.SectionTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Anchor
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Lift
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Prep
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Right
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Gear
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.HatTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Transfer
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Unload
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Bridge
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Provider
public import OAI.NumberTheory.BSD.RADCOM.C11.Stage
public import OAI.NumberTheory.BSD.RADCOM.C12.Axes
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Bake
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Condition
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Pad
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Refine
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigidity
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Specialize
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeTheory
public import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Diary
public import OAI.NumberTheory.BSD.RADCOM.C12.Stage
public import OAI.NumberTheory.BSD.RADCOM.Join.Part01
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.API
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Section
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Assembly
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.LiftProof
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Mixed
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Seat
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Prepare
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.RightProof
import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.GearProof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Match
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawProof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableProof
import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Bridge
import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Land
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Provide
import OAI.NumberTheory.BSD.RADCOM.C11.Spine
import OAI.NumberTheory.BSD.RADCOM.C12.Axes.Synthesis
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Accounts
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.BakeProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.ConditionProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Complete
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.PadProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Recover
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.RefineProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigid
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Run
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Specialization
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeProof.Service
import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Proof
import OAI.NumberTheory.BSD.RADCOM.C12.Install
import OAI.NumberTheory.BSD.RADCOM.Join.Part06
import OAI.NumberTheory.BSD.RADCOM.Join.Part07
import OAI.NumberTheory.BSD.RADCOM.Join.Part08
import OAI.NumberTheory.BSD.RADCOM.Join.Part09
import OAI.NumberTheory.BSD.RADCOM.Join.Part12
import OAI.NumberTheory.BSD.RADCOM.Join.Part14
import OAI.NumberTheory.BSD.RADCOM.Join.Part15
import OAI.NumberTheory.BSD.RADCOM.Join.Part16
import OAI.NumberTheory.BSD.RADCOM.Join.Part17
import OAI.NumberTheory.BSD.RADCOM.Join.Part18
import OAI.NumberTheory.BSD.RADCOM.Join.Part19
import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Proof

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.PaletteProvider :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.PaletteProvider :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Ferry.paletteProvider
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Chart.FreeTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.Ferry.Unload :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Unload :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Ferry.land
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.Ferry.Bridge :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Bridge :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Ferry.bridge
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Ferry.Unload)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C11.Stage :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C11.Stage :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C11.stage
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Installer)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.GuardService.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.AtoB)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.BToC)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.GradeStepTheorem)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.OpStepTheorem)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.CToE)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.PaletteProvider)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C11.Ferry.Bridge)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.Installer :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.Installer :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.installer
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.DiagTheory.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.FlattenTheory.{(0 + 1), (0 + 1), (0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.CoordTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.RefineThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.RefineThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.refineThm
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.OuterTheorem.{(0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.ConditionThm.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.ConditionThm.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.condition.{jv0}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.GaugesThm.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.GaugesThm.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.gauges.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.RigidityThm.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.RigidityThm.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.rigidity.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.CalibrateThm.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.CalibrateThm.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.calibrate.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.GaugesThm.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.RigidityThm.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.PadThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.PadThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.padding
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.SpecializeThm.{jv0, jv1, jv2} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.SpecializeThm.{jv0, jv1, jv2} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.specialization.{jv0, jv1, jv2}

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Pen.FamilyService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Pen.FamilyService :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Pen.familyService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.EvalThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.EvalThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.evaluation
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.CubeLaw)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.FamilyService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.BakeThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.BakeThm :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.CalBase.bake
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.FlatTheory.{(0 + 1), (0 + 1), (0 + 1)})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.Calibration :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.Calibration :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.calibration
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.RefineThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.ConditionThm.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.CalibrateThm.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.PadThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.SpecializeThm.{(0 + 1), (0 + 1), (0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.EvalThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.CalBase.BakeThm)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Diag.BakeTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.BakeTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.bakeTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{(0 + 1)})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.ChartTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.DiagonalTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.DiagonalTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.Desk.theorem_diagonal
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.FamilyService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Eul.GramTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C12.Synthesis :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C12.Synthesis :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C12.Axes.synthesis
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C12.DiagonalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.FamilyService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.SeatTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.SeatTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.seatTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.MixedTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.MixedTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.mixedTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.FamilyService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Diag.RightTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.RightTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Diag.provideRight.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.Pack.Theory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.LiftTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.LiftTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.liftTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.RightTheory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.PrepTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.PrepTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.providePrep.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.BareTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.FamilyService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.Laws)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Diag.PadTheory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionDiagTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.SectionDiagTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.sectionDiagTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PriceTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.AlgebraTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.StableRankTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.StableRankTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.StableProof.stableRankTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.LocalTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.HatTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.HatTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.hatTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.ST.UpgradeService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PrSlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.InputThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PhasePriceTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionDiagTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.StableRankTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.RawTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.RawTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.rawTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PhasePriceTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.InputThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PrSlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.HatTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.BuildMatchTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.BuildMatchTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.buildMatchTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.RFUITheory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.GearTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.GearTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.gearTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PrSlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PhasePriceTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PushThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.ST.UpgradeService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.AbilityTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.AbilityTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.abilityTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.HatTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PrSlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.RawTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.RFUITheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.BuildMatchTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.GearTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Renew.ExtensionTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.ExtensionTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Renew.extensionTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Pen.FamilyService)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.SeatTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.MixedTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.LiftTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.PrepTheory.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Renew.AbilityTheory.{jv0})
