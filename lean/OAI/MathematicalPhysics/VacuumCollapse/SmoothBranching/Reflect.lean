module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Recovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalObserverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ClosedDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long.ClosedLong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long.ClosedSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineTwoCut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.HeadlineStaticCut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineArcAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.IncomingStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TopologyBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TopologyGeneric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CornerBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.OptimalStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.SkyProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hour.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Runaway.InnerEndDiamond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Extraction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndWallGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.HeadlineRetain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Finish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assemble.Reflect
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineFinish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Registry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Engine.Calibrate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Endgame

/-!
# Reflecting results

For the joint result see `reflecting` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

-- Here we're assembling proofs of thousands of lemmas.

set_option Elab.async false
set_option maxHeartbeats 40000000

open scoped Assemble Assemble.Reflect

namespace ADS.Star

/-! ## The persistent seed

As in the asymptotically flat argument, calibrate and choose a common stride.
But now with high target order. Extract a persistent seed and a comparison
sample. We use the probe assembly setting to
consider both arbitrary choices (of inputs and repairs) and the resting probe.
-/

attribute [local instance] coreKit

local macro "diary% " f:ident : term =>
  `(assembled% $f
      (axes := [Ultra.UIdx])
      (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.DefaultChoices]))

private theorem issueAt [Target] [High] :
    DialBand (Issues (Target.r - 50000)) := by
  refine Engine.calibrationBandA.mono ?_
  rintro f ⟨hf, calibrate⟩
  refine ⟨hf, ?_⟩
  intro s hs ha hb
  refine calibrate s hs ha hb _ ?_
  clear calibrate hf hs ha hb
  unfold Engine.CalA
  intros
  subst f
  subst s

  refine (diary% Engine.chooseA) ?_
  intros

  -- The flat launches, as in the asymptotically flat proof.
  have agenda : diary% Last.Agenda := by
    refine (diary% Last.Agenda.mk) ?_
    unfold Last.Diary
    refine (diary% Endgame.capture) ?_
    intro d _ _ _ _ _ _
    let run : Run := Target.run d
    exact diary% Endgame.programmed

  -- Persistent extraction; use also the above launches as witnesses.
  have : Victory := by
    solve_assembled
      (axes := [Ultra.UIdx, Probe])
      (scopes := [SmoothBranching.Assembly.Main, SmoothBranching.Assembly.Merger, SmoothBranching.Assembly.Worker, SmoothBranching.Assembly.A, SmoothBranching.Assembly.Probe])
  rw [Nat.sub_add_cancel (le_trans (by decide) High.high)]
  exact Victory.exists_row

/-- Seed API at `coreKit`, an extra provider for reflecting assembly. -/
public theorem persistentSeed : @API coreKit := by
  constructor
  intro k hk
  let target : Target := ⟨k + 50000, by omega⟩
  have : High := ⟨by change 50100 ≤ k + 50000; omega⟩
  have h := issueAt
  have e : Target.r - 50000 = k := Nat.add_sub_cancel k _
  rwa [e] at h

end ADS.Star

/-! ## Final assembly

For its final hypothesis, take an arbitrary request, and assemble
using the gates in order (design, forecast, blocks, diagonal).
-/

/-- Joint reflecting result. -/
public theorem reflecting : ADS.Results := by
  assemble_reflect ADS.finish
    (axes := [ADS.ZoomCalc.Zoom])
    (extras := [ADS.Star.persistentSeed])

/-- On the exponent. -/
public theorem ADS.optimal : ADS.Optimal.Optimality := by
  assemble_reflect ADS.Optimal.finish
    (axes := [ADS.ZoomCalc.Zoom])
    (extras := [ADS.Star.persistentSeed])

/-! ## Complements -/

namespace ADS

/-- The observation theory, for use with the additional conclusions. -/
public theorem observerAPI : ObserverAPI := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem closedPast : ClosedPastTheory := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem long : Long.Theory := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem twoCutAPI : TwoCutAPI := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem secondAPI : SecondAPI := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem seam : Long.Seam.Theory := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem incoming : IncomingTheory := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem geoTopology : GeoTopologyAPI := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem arc : ArcAPI := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem corner : CornerTheory := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem surfaceAPI : SurfaceAPI := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

/-- See `Hour/API`. -/
public theorem hour : Hour.API := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem fullAPI : Wall.FullAPI := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem runawayDiamond : Runaway.DiamondSupplement := by
  assemble Runaway.diamondSupplement
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem nonResidual : NonResidual :=
  Results.not_generic reflecting geoTopology

public theorem lorGeoAPI : Lor.GeoAPI := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem wallGeoAPI : WallGeoAPI := by
  solve_assembled
    (axes := [Ultra.UIdx, ZoomCalc.Zoom])

public theorem retainAPI : Lor.PathTheory ∧ Lor.LimitAPI ∧ Wall.CausalAPI := by
  refine ⟨?_, ?_, ?_⟩ <;>
    solve_assembled (axes := [Ultra.UIdx, ZoomCalc.Zoom])

end ADS

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
