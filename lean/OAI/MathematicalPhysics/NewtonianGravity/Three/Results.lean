module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Assembly
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Reserve
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Mint
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.PacketSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.StaticMain
public import OAI.MathematicalPhysics.NewtonianGravity.Three.StaticSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.StripSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Calibration
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid.Proof
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CG.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CH.Virtual
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CJ.Compiler
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Placement
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Terminal.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Terminal.Unique
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CLMain
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot.End
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot.Family
public import OAI.MathematicalPhysics.NewtonianGravity.Physics
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot.Prediction
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Result
public import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Theorem
public import OAI.MathematicalPhysics.NewtonianGravity.Three.SK
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Assembler
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Construction
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Tower
public import OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Main
public import OAI.MathematicalPhysics.NewtonianGravity.ParabolicMain
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PlugMain
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Prony.Result
public import OAI.MathematicalPhysics.NewtonianGravity.CircuitNC
public import OAI.MathematicalPhysics.NewtonianGravity.Rev.Main
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Answers
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Borel
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
public import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Geometry
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Smooth
import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Live
import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.Static

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Results

/-! ## CA: isolated installation and slot perturbation -/

variable (epoch : Two.EpochAPI) (two : Two.Final.Main)

include epoch

theorem crossing : CrossingAPI := Compact.crossingAPI epoch

theorem perturb : Compact.Perturb := by
  have fam := Compact.Shoot.familyAPI epoch
  exact Compact.Shoot.conclude epoch fam (Compact.Shoot.prediction fam)

theorem slots : Compact.Slots :=
  Compact.slots epoch (perturb epoch)

include two

theorem parabolic : Parabolic.Spec :=
  Parabolic.main epoch two.passage Parabolic.excursionPrinciple

theorem installation : Lab.Contract :=
  Lab.contract two BandGrid.reserve (crossing epoch) (slots epoch) (parabolic epoch two)

omit epoch two

/-! ## CB – CE and CK: engines and low-level compilation

Also `CB.contract` itself.
-/

theorem macros : Macro.AssemblerTheorem :=
  Macro.assemblerTheorem Rev.compilerTheorem

theorem static : CD.StaticSpec :=
  CD.staticSpec macros CC.minting

theorem shear : CC.ShearTheorem :=
  CC.Static.shear CC.minting static

theorem linear : CE.LinearTheorem :=
  CC.Static.linear CC.minting static

theorem packet : CC.PacketTheorem :=
  CC.Live.theorem_of CC.minting static

theorem gateway : CE.GatewayTheorem :=
  CD.gatewayTheorem CC.minting static

theorem calibration : CE.CalibrationTheorem :=
  CE.calibration linear gateway

theorem tick : CE.Tick.Contract :=
  CE.Tick.contract calibration

theorem arms : CK.Arms.Contract :=
  CK.Arms.contract static shear calibration

/-! ## CF – CH: from tides to virtual Hamiltonians -/

theorem compression : CF.Compression.Spec :=
  CF.Compression.spec BCH.results

theorem cf : CF.Contract :=
  CF.contract CF.Mid.spec compression

theorem tower : Mask.TowerTheorem :=
  Mask.towerTheorem Mask.emulationTheorem

theorem cg : CG.Contract :=
  CG.contract BCH.results tower

theorem ch : CH.Contract :=
  CH.contract CHwords.contract BCH.results SK.contract CH.virtualTheorem

/-! ## CI, CJ and CL: processor -/

theorem runtime : CJ.RuntimeTheorem :=
  CJ.runtimeTheorem Baker.compilerTheorem

theorem digital : ND.DigitalTheorem :=
  ND.digitalTheorem geometryTheorem

theorem plug : Plug.Contract :=
  Plug.contract cg ch CI.contract runtime digital
    CL.sequencerTheorem CL.dispatchTheorem

/-! ## Encounter theorem, using also CKb (terminal glue) -/

include epoch

theorem terminal : Terminal.Glue :=
  Terminal.glue (crossing epoch)

include two

theorem encounter : FullEncounterTheorem :=
  Assembly.encounter (installation epoch two)
    CB.contract packet tick arms cf plug (terminal epoch) CL.virtualTheorem

end OAI.MathematicalPhysics.NewtonianGravity.Three.Results
