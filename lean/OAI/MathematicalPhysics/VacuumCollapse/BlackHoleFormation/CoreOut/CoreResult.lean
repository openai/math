module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Result
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.LawSourceProduction

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.CoreStride
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.CoreExtract
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Calibration
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePattern

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.TacticAssemble
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Collect
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreSphereAssembly
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Replay.Show
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Provider
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Redshift.BulkMake
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.LocalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux.Solver
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreMergerProviders
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.VacuumWorker
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreCordProviders
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Issue
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawSourceProviders
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FlatRegistry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Cap.Proof

/-!
# Launch and production

Here we go from the existence of a dynamical target and the calibration
theorem to the production of a persistent row with an asymptotically
flat sample; across the row we have a common cue letting us target the law.

We use calibration, then choose the short stride for communication and
emitter tests. We run the launch, using:

* the replay of the calibration in the interior;
* the merger and repair, giving the passage through the horizon;
* emitter tests and the echo, allowing us to exploit the calibration
  on the actual chambers.

The argument works universally over probes. We can follow arbitrary
allowed choices of inputs and repairs, one per row. We've already picked
workers, centers, and the row plan. Now for each probe we get a postcondition:
eventually we're successful with the law as planned. So on each sufficiently
late row we win on every allowed choice. Persistence uses lower
hemicontinuity (not a continuous choice of repair).

Finally we select a row late enough to also get the matched sample via the
resting probe, which uses the centers. Further thinning lets us promise the
law for selected labels. See `Core.Extract`,
`Law.Source.Perform`.

The distinction between resting and arbitrary probe is reflected in
assembly by the use of `Probe` as an axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 40000000

section
open SmoothBranching
open scoped SmoothBranching.Assemble

open SmoothBranching.ADS.Star BlackHoleFormation.Core

attribute [local instance] Law.pattern

private theorem launch [Target] [High] [Candidate] [CandidateOK] :
    LaunchWin := by
  let : Cal.Fork := ⟨false⟩
  let : Cal.ClosedCase := ⟨rfl⟩
  let : Cal.Prize := ⟨fun _ => True⟩
  refine (assembled% BlackHoleFormation.Core.collect (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.DefaultChoices])
    (extraScopes := [BlackHoleFormation.Assembly.Core])
    (extras := [Stab.Projection.frozenMode, Stab.Projection.makeFrozen])) _ ?_
  unfold Calibrated
  intros
  refine (assembled% chooseStride
    (axes := [Ultra.UIdx])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.Probe])
    (extraScopes := [BlackHoleFormation.Assembly.Core])) ?_
  intros
  solve_assembled
    (axes := [Ultra.UIdx, Probe])
    (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.Probe])
    (extraScopes := [BlackHoleFormation.Assembly.Core])

public theorem production [Stat.StochasticTarget] : Production := by
  apply Law.production
  intro _ _ _ high
  have : High := ⟨high⟩
  have : LaunchWin := launch
  exact LaunchWin.achieved

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.CoreOut.production

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut
