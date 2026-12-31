module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Literal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Settling

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Endgame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FlatRegistry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.ProofStaticModels
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF.Preparation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoastFoot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Curve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.ScriHandoff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.ScriKick
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main.KerrRegistryBridge
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.CoreResult
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PulseAssembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Assembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.OpticsAssembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalRegistry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawAssembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.Temp.Assembly

/-!
# The examples of Paper VI

We get A and B together with the strength, readings and laws of Paper VI.

See `Endgame` for the top level of the argument. Here we discharge its
interface assumptions by assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 40000000

open SmoothBranching
open scoped SmoothBranching.Assemble

private theorem results [Plan.API] [Optics.SelectAPI] [Physical.ProduceAPI] [InvariantAPI]
    [NP.Alt.CircleAPI] [StrengthAPI] :
    ReadingsTheorem ∧ ProductionStrength ∧ Literal.Supplement :=
  ⟨endgame, Plan.productionStrength, Literal.supplement⟩

private theorem proof : ReadingsTheorem ∧ ProductionStrength ∧ Literal.Supplement :=
  assembled% results
    (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.DefaultChoices, BlackHoleFormation.Assembly.Main])

public theorem productionStrength : ProductionStrength := proof.2.1

public theorem literalSupplement : Literal.Supplement := proof.2.2

public theorem readingsTheorem : ReadingsTheorem := proof.1

public theorem measuringConcealment : MeasuringConcealment :=
  readingsTheorem.measuringConcealment

public theorem formationAndConcealment : FormationAndConcealment :=
  measuringConcealment.formationAndConcealment

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
