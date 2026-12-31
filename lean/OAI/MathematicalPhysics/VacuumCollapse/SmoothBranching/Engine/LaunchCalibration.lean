module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Fork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalProgramFast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Pins
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.FullPin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.StationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Calib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Stride
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.RollFuel

/-!
# The calibration result and stride selection

This is an interface file; in particular, existence
assertions are expressed using continuations for the convenience of assembly.

`CalA/C` enumerate the classes we have after calibration (A or C case).
* `PrescribedA/C`: calibration predicate on firmware
* `CalibratedA/C`: calibration result in ordinary terms
* `ConcludesA/C`: corresponding stage of the ultrapower construction
* `combineA/C`: how to assemble the calibration result (in fact, throughout
  a band of κ's)

Then `chooseA/C` choose a common stride for the various arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine

set_option autoImplicit false

@[expose] public section

section
open Filter

variable [Target]

def CalA (f : Firmware) (s : Script) (P : Prop) :=
  ∀ [EngineConfig] [Era]
    [BaseStation] [BiGauge] [ECore] [Merger.PinChoice] [Issue] [BiSeries]
    [Interior.Scene] [Interior.Service]
    [EmitterStart] [Attach.Setup],
  ∀ [ConfigValid] [Era.Valid] [BaseOK] [Interior.API]
    [Merger.IBase] [Merger.ISeries] [Merger.EBase] [Merger.Compatible] [Merger.OnSchedule]
    [Merger.Pins] [Merger.GateReady] [Launch.ReadyToSplice]
    [Emitter.Ready] [Attach.SetupOK] [Attach.Placement] [Attach.RollSupport],
  ∀ [Merger.ClosedZone] [Attach.RoundCase]
    [SceneData] [SceneOK] [Obs.Calib] [Obs.EGain.GoodBase],
    EngineConfig.fw = f → EngineConfig.script = s → P

def CalC (f : Firmware) (s : Script) (P : Prop) :=
  ∀ [EngineConfig] [Era]
    [BaseStation] [BiGauge] [ECore] [Merger.PinChoice] [Issue] [BiSeries]
    [Interior.Scene] [Interior.Service]
    [EmitterStart] [Attach.Setup],
  ∀ [ConfigValid] [Era.Valid] [BaseOK] [Interior.API]
    [Merger.IBase] [Merger.ISeries] [Merger.EBase] [Merger.Compatible] [Merger.OnSchedule]
    [Merger.Pins] [Merger.GateReady] [Launch.ReadyToSplice]
    [Emitter.Ready] [Attach.SetupOK] [Attach.Placement] [Attach.RollSupport],
  ∀ [StopCore] [Attach.CreaseCase] [Merger.FullPinClass],
    EngineConfig.fw = f → EngineConfig.script = s → P

def PrescribedA (f : Firmware) : Prop :=
  f.Valid ∧ ∀ s, f.Allows s → FastSeq s.a → FastSeq s.b → ∀ P, CalA f s P → P

def PrescribedC (f : Firmware) : Prop :=
  f.Valid ∧ ∀ s, f.Allows s → FastSeq s.a → FastSeq s.b → ∀ P, CalC f s P → P

def CalibratedA : Prop := DialBand PrescribedA

def CalibratedC : Prop := DialBand PrescribedC

open Cal Ultra

class ConcludesA [Device] [Program] : Prop where
  ev : Ev (∀ P, CalA Device.fw Program.script P → P)

class ConcludesC [Device] [Program] : Prop where
  ev : Ev (∀ P, CalC Device.fw Program.script P → P)

section
variable [Fork]

@[instance_reducible] def makePrize : Prize where
  goal := match Fork.crease with
    | false => PrescribedA
    | true => PrescribedC

attribute [local instance] makePrize

lemma combineA [ClosedCase] [Device] [DeviceOK] [Critical]
    (post : ∀ [Program] [ProgramOK] [ProgramFast], ConcludesA) :
    CalibratedA := by
  have h := Critical.band
  unfold makePrize at h
  simp only [ClosedCase.eq] at h
  apply h
  refine prescribe (fun f s => ∀ P, CalA f s P → P) ?_
  intro _ _ _
  let := post
  exact ConcludesA.ev

lemma combineC [CreasedCase] [Device] [DeviceOK] [Critical]
    (post : ∀ [Program] [ProgramOK] [ProgramFast], ConcludesC) :
    CalibratedC := by
  have h := Critical.band
  unfold makePrize at h
  simp only [CreasedCase.eq] at h
  apply h
  refine prescribe (fun f s => ∀ P, CalC f s P → P) ?_
  intro _ _ _
  let := post
  exact ConcludesC.ev

end

variable [BaseStation] [BaseOK] [Bus]
variable [EmitterStart] [EngineConfig] [Era] [Issue] [Emitter.Ready]

lemma chooseA [ECore] [SceneData] [SceneOK] [Obs.EGain.GoodBase]
    [Graph.Scene.FitAPI] [Obs.Block.StationAPI]
    {P : Prop}
    (k : ∀ [Stride] [BusStride] [Emitter.Staged] [SceneRadius] [SceneStride]
            [Obs.Bunched] [Obs.EGain.GoodStride], P) : P := by
  obtain ⟨n, h, hbus, hemit, hscene, hbunch, hgood⟩ :=
    ((eventually_gt_atTop 0).and (Bus.stride.and (Emitter.Ready.stride.and
      (SceneOK.stride.and (Obs.Bunched.stride.and Obs.EGain.GoodBase.stride))))).exists
  let : Stride := ⟨n, h⟩
  obtain ⟨radius, hr⟩ := hscene rfl
  exact @k _ (hbus rfl) (hemit rfl) radius hr (hbunch rfl) (hgood rfl)

omit [Target] in
lemma chooseC {P : Prop}
    (k : ∀ [Stride] [BusStride] [Emitter.Staged], P) : P := by
  obtain ⟨n, h, hbus, hemit⟩ :=
    ((eventually_gt_atTop 0).and (Bus.stride.and Emitter.Ready.stride)).exists
  let : Stride := ⟨n, h⟩
  exact @k _ (hbus rfl) (hemit rfl)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Engine.makePrize

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine
