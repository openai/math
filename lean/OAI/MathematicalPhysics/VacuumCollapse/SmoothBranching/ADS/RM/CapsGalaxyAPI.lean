module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyLocality
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge

/-!
# Interface for galaxies, windows and deep locality

* `[PaneAPI]`: elementary unit grid.
* `[GalaxyAPI]`: windows and their operations, deep locality and agreement,
  and diagonal methods.
* `[BrightSky]`, `[FlashGate]`: diagonal properties, for after passing to
  the sparse regime.

For statements available through these contracts see `Arc` (grid), `Windows`,
`Deep` (operators) and `Locality` (fields); for the definitions see `Defs`.
Here we add methods for passing deep locality through the diagonalization.

See e.g. ADS ysetup for why we want this kind of locality. In our setting
of a periodic long cylinder, we can use a grid of unit windows `pane`
with exact bandlimitation and an exact partition of unity. A field can be
localized on a long intermediate scale encompassing a given *galaxy*, by
applying the bandlimited multiplier `Wide`, with negligible effect inside.
After diagonalization the errors in these localization operations are
tiny to all orders even in the later scale `m` (for example, an individual
window's tail is this small once the time distance is as large as any
positive power of `d⁻¹`).

We additionally keep track of a property `Deep` of operators to ensure
locality up to those same tiny errors; this is not generally automatic
from operator-calculus estimates at the sparse stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Charge
open Ultra

/-- Techniques to arrange `Deep` at the diagonalization step. -/
class StarFacts.Diagonal : Prop where
  /-- Carry a guarantee for an internal class of operators onto the diagonal. -/
  deep_gate [Request] [Design] [Blocks] {I J}
    {P : [Track] → Hy (COp I J → Prop)}
    (h : ∀ [Track] (T : Hy (COp I J)), Ev (P T) → Deep T) :
    DiagGate (∀ T : Hy (COp I J), Ev (takeDiag P T) → Deep T)
  deep_family [Request] [Design] [Blocks] {I J} {α : Type} [Nonempty α]
    (X : [Track] → Hy (α → COp I J)) (P : [Track] → Hy (α → Prop))
    (h : ∀ [Track] (a : Hy α), Ev (P a) → Deep (X a)) :
    DiagGate (∀ a : Hy α, Ev (takeDiag P a) → Deep (takeDiag X a))
  deep_transfer [Request] [Design] [Blocks] {I J} (X : [Track] → Hy (COp I J))
    (h : ∀ [Track], Deep X) :
    DiagGate (Deep (takeDiag X))
  /-- For a fixed profile with universal regularity under period variation.
  The operator itself is specified just in terms of the period, so
  reindexing in the ultrafilter index doesn't change the prescription. -/
  deep_station [Request] [Design] [Blocks] {I J} [Fintype I] [Fintype J]
    (T : [Period] → COp I J) (k : ℝ)
    (h : ∀ [HPeriod], Smooth .base 1 k T) :
    DiagGate (Deep T)

export StarFacts.Diagonal (deep_gate deep_family deep_transfer deep_station)

class GalaxyAPI : Prop where
  shutters : StarFacts.Shutters
  partitions : StarFacts.Partitions
  unions : StarFacts.Unions
  wideOps : StarFacts.WideOps
  uniform : StarFacts.Uniform
  scales : StarFacts.Scales
  tails : StarFacts.Tails
  kernel : StarFacts.Kernel
  deepSimple : StarFacts.DeepSimple
  deepAlgebra : StarFacts.DeepAlgebra
  deepLanes : StarFacts.DeepLanes
  separated : StarFacts.Separated
  deepBuilders : StarFacts.DeepBuilders
  agreement : StarFacts.Agreement
  agreeTests : StarFacts.AgreeTests
  agreeOps : StarFacts.AgreeOps
  localize : StarFacts.Localize
  diagonal : StarFacts.Diagonal

attribute [instance] GalaxyAPI.shutters GalaxyAPI.partitions GalaxyAPI.unions GalaxyAPI.wideOps
  GalaxyAPI.uniform GalaxyAPI.scales GalaxyAPI.tails GalaxyAPI.kernel GalaxyAPI.deepSimple
  GalaxyAPI.deepAlgebra GalaxyAPI.deepLanes GalaxyAPI.separated GalaxyAPI.deepBuilders
  GalaxyAPI.agreement GalaxyAPI.agreeTests GalaxyAPI.agreeOps GalaxyAPI.localize GalaxyAPI.diagonal

/-! ## Some rules for structural propagation

In particular the abbreviations `Moot` and `Motif` here get marked for
predicate unfolding. -/

attribute [charge_unfold] Moot Motif

attribute [charge_rule]
  Deep.one Deep.zero Deep.neg Deep.add Deep.sub Deep.smul Deep.smul_real
  DeepLane.zero DeepLane.neg DeepLane.add DeepLane.sub DeepLane.smul DeepLane.smul_real
  deep_spatial DeepLane.of_spatial

attribute [charge_key 1] Near Around
attribute [charge_key 2] Agree

attribute [charge_rule]
  Near.zero Near.neg Near.add Near.sub Near.smul Near.smul_real Near.bar
  Around.zero Around.neg Around.add Around.sub Around.smul Around.smul_real Around.bar
  Agree.neg Agree.add Agree.sub Agree.smul Agree.smul_real Agree.bar

section

variable [GalaxyAPI] [Request] [Design] [Scene] {I : Type} [Fintype I]

@[charge_rule] theorem deep_windowOp (i : HPane) :
    Deep (windowOp (I := I) i) :=
  deep_scalarOp (.of_forall (window_shutter i).memLp)

@[charge_rule] theorem deep_tile (i : HPane) :
    Deep (tile (I := I) i) :=
  deep_scalarOp (.of_forall (tile_shutter i).memLp)

@[charge_rule] theorem deep_film (i : HPane) :
    Deep (film (I := I) i) :=
  deep_scalarOp (.of_forall (film_narrow i).memLp)

@[charge_rule] theorem deep_pane (i : HPane) :
    Deep (pane (I := I) i) :=
  deep_scalarOp (.of_forall (pane_narrow i).memLp)

@[charge_rule] theorem deep_Wide (i : HPane) :
    Deep (Wide (I := I) i) :=
  deep_scalarOp (.of_forall (Wide_narrow i).memLp)

@[charge_rule] theorem deep_quilt (i : [UIdx] → Finset Pane) :
    Deep (quilt (I := I) i) :=
  deep_scalarOp (.of_forall (quilt_shutter i).memLp)

@[charge_rule] theorem deep_mosaic (i : [UIdx] → Finset Pane) :
    Deep (mosaic (I := I) i) :=
  deep_scalarOp (.of_forall (mosaic_narrow i).memLp)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
