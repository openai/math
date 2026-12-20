module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Strong
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Pace
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Ripe
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Stitch
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Outer
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Affine
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Input
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.AlgebraTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.RectTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.StarTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.SoftHard
public import OAI.NumberTheory.BSD.RADCOM.Join.Part01
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
public import OAI.NumberTheory.BSD.RADCOM.ST.Services
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Service
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvidePacer
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvideRipen
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay.Provide
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LimitCoords
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Provider
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Split
import OAI.NumberTheory.BSD.RADCOM.C07.D.LocalProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.InputProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelProof
import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionRules
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Atlas
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Audit
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Focus
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Fuse
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Gain
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernels
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Passage
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Algebra
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Phase
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Price
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Star
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Fun
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Optimizer
import OAI.NumberTheory.BSD.RADCOM.C09.Star.SHService
import OAI.NumberTheory.BSD.RADCOM.Join.Part05
import OAI.NumberTheory.BSD.RADCOM.Join.Part07
import OAI.NumberTheory.BSD.RADCOM.Pressure.Tensor
import OAI.NumberTheory.BSD.RADCOM.ST.CheapProof
import OAI.NumberTheory.BSD.RADCOM.ST.Upgrade

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Pacer :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.Pacer :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.Folner.providePacer

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Ripen :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.Ripen :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.provideRipen

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.Lift.Outer.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Lift.Outer.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.Lift.outer_service.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.CoordTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.TrimTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BookData.Compact.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.BookData.Keep)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sep.LimitKeep.{jv0})
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Coh.Limit.Theory.{jv0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C04.FA.Stitch :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.Stitch :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay.provide
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.Sheet.UPTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Lift.Outer.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.RFTransport :
    @_root_.OAI.NumberTheory.BSD.RADCOM.RFTransport :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.rfTransport

public theorem OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.SlotTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.provideSlotTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C04.Engine.EngineThm.{(0 + 1), 0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.SlotAffine :
    @_root_.OAI.NumberTheory.BSD.RADCOM.SlotAffine :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.provideSlotAffine

public theorem OAI.NumberTheory.BSD.RADCOM.Join.Coh.RTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.Coh.RTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.rTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotAffine)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.LocalTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.LocalTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.localTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.KernelTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.kernelTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.LocalTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PrSlotTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.PrSlotTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.prSlotTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.ST.CheapService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.ST.CheapService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.ST.cheapProof
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PrSlotTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.ST.UpgradeService :
    @_root_.OAI.NumberTheory.BSD.RADCOM.ST.UpgradeService
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.ST.upgrade
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.PrSlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.ST.CheapService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.InputThm :
    @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.InputThm
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.inputThm
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.LocalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.SlotTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.ST.UpgradeService)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Atlas :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.Atlas :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rotor.atlas_task

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Passage :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.Passage :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rotor.passage_provider

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Audit :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.Audit :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rotor.audit_task

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Action :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.Action :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.actionTask

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Fuse :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.Fuse :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rotor.FusionProof.provide

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Kernels :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.Kernels :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rotor.KernelProof.provide

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Gain :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.Gain :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.Rotor.GainProof.provide

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Focus :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.Focus :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.focus

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks.coreTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Atlas)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Passage)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Audit)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Action)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Fuse)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Kernels)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Gain)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTasks.Focus)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.AlgebraTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.AlgebraTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.algebraTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.TensorPressureTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.tensorPressureTheory

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.SectionTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.sectionTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.RectangleTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.RectangleTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.rectangleTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C09.SoftHard.Service.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C09.SoftHard.Service.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C09.SoftHard.service.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.OptimizerTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.OptimizerTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.optimizerTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C09.SoftHard.Service.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.StarTheory.{jv0} :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.StarTheory.{jv0} :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.starTheory.{jv0}
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.TensorPressureTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.AlgebraTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.RectangleTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.OptimizerTheory)

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.PriceTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.PriceTheory :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.priceTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.AlgebraTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.SectionTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.StarTheory.{0})

public theorem OAI.NumberTheory.BSD.RADCOM.Join.C08.PhasePriceTheory :
    @_root_.OAI.NumberTheory.BSD.RADCOM.C08.PhasePriceTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory) :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.C08.phasePriceTheory
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EvalTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.KernelTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.PhaseRF.InputThm)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.CoreTheory)
      (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.C08.PriceTheory)
