module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelFoldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchStrong

/-!
# Deck propagation

Remaining contracts for the flat future propagation; see
`Middle.Base`.

* Pre-run, with `Target`: for the reference (`Deck`) assume
  `DeckOK` (local geometry), `DeckStatic`, `DeckFar`, `DeckMatch`.
* Run: assume convergence
  (`LaunchConvergence`, `StrongConvergence`) from the launch,
  and `Folds` with `FoldsOK` for the data on the fold.
* Get `Mids`, `MidsOK`, `TraceOK`.
* Pick `Labels` with `LabelsOK`.
* Get `Fars`, `BridgesOK`, `FarsOK`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle

set_option autoImplicit false

@[expose] public section

/-- Static exact end of the middle reference and positive mass. -/
class DeckStatic [RestMass] [Deck] : Prop where
  pos : 0 < RestMass.μ
  tail : Deck.ref.StaticTail RestMass.μ

/-- The gate level admits Far propagation. -/
class DeckFar [Target] [Deck] : Prop where
  accepts : Deck.ref.Accepts (Target.r + 1000 + 100) (Target.r + 1000)

/-- Reference through the specified region starts with data
matching the reference of the rounded fold. -/
class DeckMatch [BaseStation] [LaunchBase] [ECore] [Deck] : Prop where
  region : Deck.ref.region Deck.ref.hi ⊆ foldDomain
  data : Set.EqOn (Coord.sliceData Deck.ref.gm 0) foldRef (Deck.ref.region Deck.ref.hi)

class TraceOK [Deck] [Mids] [Folds] : Prop where
  traces : Traces Deck.ref Mids.gm Folds.data

class FarsOK [Run] [LaunchMode] [Deck] [Fars] : Prop where
  reaches : Reaches Deck.ref (Run.r + 1000) LaunchMode.strong Fars.h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle
