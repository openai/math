module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSoft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastReprise

/-!
# First obligations, cell by cell

Cf. `Take.Solo`. The criteria here are up to having a viable
individual cell and being ready to compare different runs;
not yet the clearance or riding criteria between different
staves, nor special sharp probe families. See also `Card`:
the layers of ADS rgeo are indexed by `Role` here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- The stave runs (even at cheaper rates if requested in
the initializing year), has refresh compatibility and admits
the echo comparison. -/
structure Role.Score (r : Role) : Prop where
  live : r.Live
  refresh : r.Refresh
  reprise : r.Reprise

end

class Unary : Prop where
  score [AlmanacTables] [Zoom] [Desk] [Calendar] (r : Role) : r.Score

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem Unary.reprise [Unary] (r : Role) : r.Reprise := (score r).reprise
theorem Unary.refresh [Unary] (r : Role) : r.Refresh := (score r).refresh

theorem Unary.runs [Unary] (r : Role) : r.Runs :=
  fun _ hp _ hs _ e _ h => (score r).live hp hs e h.pays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
