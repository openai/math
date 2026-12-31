module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Statement

import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Atlas.Packing
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Extraction
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Pasting
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble

-- Providers for internal contracts.
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Evo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeFinish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialFinish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeImpl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Column.ColumnMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Calc.PlaneStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Venue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeleyProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.MoserImpl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairTarget
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Tempo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Wire
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickProof
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Birth
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOLengthProof
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOProof
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Compare
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Count
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Identify
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.Proof
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun.RFEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.SmoothGal
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.RFPairTicket
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Render
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferEndpoint
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionAuxDeriv
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.FactoryProof
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Grow
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.PrimitivesProof
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WKB

/-!
# Focusing by vacuum waves

Final assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

open SmoothBranching
open scoped SmoothBranching.Assemble

private theorem finishFocusing [RunAPI] [Optic.Kernel.CorrectorAPI] [Optic.AgreesAPI] :
    ∀ (Y : Mfd 3) [Pack Y], FocusingOn Y := by
  intro Y _ g f gas D hd hf
  obtain ⟨a, hm, ha⟩ := Dressing.dress gas
  exact realization_of_matches hm gas.onStage hd (ha.trans hf)

/-- The theorem in any packed atlas. -/
public theorem focusing_on : ∀ (Y : Mfd 3) [Pack Y], FocusingOn Y := by
  assemble finishFocusing (scopes := [SmoothBranching.Assembly.Main, LightFocusing.Beam.Assembly]) (axes := [Ultra.UIdx])

/-- Paper III, principal result A: focusing by vacuum waves. -/
public theorem focusing_by_vacuum_waves : Focusing := by
  intro M _ reg oriented
  obtain ⟨c, ⟨p⟩, same⟩ := Atlas.exists_pack M reg oriented
  exact ⟨c, same, p, focusing_on _⟩

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
