module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Face

/-!
# Certification for special geometries at renewal

ADS `rattach`. `Postage` is already available before formulating the
nomination for the next year. It certifies that, where we need them,
the current actual nomination and zones coincide with the ones of
the special geometries for the upper and lower calculations. Also the
shade markers are already available, giving smooth axial cutoffs
for renewing.

`Circle`: the zones for the nomination one year ahead also match the
special ones. We can then pass that guarantee into the next step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open Stage Stage.Scenario Silo

/-! ## Zones -/

namespace Mail

/-- Clip the scores: we are not trying to attain
agreement of special geometries in unrelated parts of the world. -/
def clip {R : Type} [Field R] [LinearOrder R] (t : R) : R := max (-10) (min 8 t)

/-- Bool argument: upper (`true`) or lower (`false`) operation. -/
def costFn (u : Bool) {R : Type} (a : Relay.Atlas R) : (Fin 4 → R) → R :=
  if u then a.hi else a.lo

variable [Request] [Design] [Forecast] [Relay.Loom] [Zoom]

abbrev cost (u : Bool) (b : Brochure) (v : K) : KV 4 → K :=
  costFn u (Relay.Loom.atlasK b.print (b.ledger v))

/-- Zone at score capped by a real threshold (up to infinitesimals). -/
def zone (u : Bool) (b : Brochure) (v : K) (a : ℝ) : Set (KV 4) :=
  {x | Zones.capped (cost u b v x) a}

abbrev special (u : Bool) (o : Office) : Brochure :=
  if u then o.hi else o.lo

/-- A cutoff finer than the shade markers, to remember gains. -/
structure Shutter (b : Brochure) (m : KV 4 → K) : Prop
    extends Shade.Fit (b.slip.x * c 92) b.slip.time.inherited m where
  closed {u v x} : x ∈ zone u b v (-9) → m x = 0
  opened {v x} : (∀ u, x ∉ zone u b v (-8.1)) → m x = 1
  rotate {x} : b.hall.R x ≤ 0.111 → ∀ φ, m (AxK.rot φ x) = m x

/-- The current zones and nominations agree over the ranges needed. -/
structure Address (b : Brochure) (o : Office) : Prop where
  match_zone (u v) {a} : a ∈ Set.Icc (-10) 7 →
    zone u b v a = zone u (special u o) v a
  nom (u v) : Set.EqOn (b.nom v) ((special u o).nom v) (zone u b v 7)

structure Markers (b : Brochure) (m : Bool → KV 4 → K) : Prop where
  one {u v x} : x ∈ zone u b v 4 → m u x = 1
  zero {u v x} : x ∉ zone u b v 6 → m u x = 0
  rotate (u) {x} : b.hall.R x ≤ 0.111 → ∀ φ, m u (AxK.rot φ x) = m u x

structure Ready (b : Brochure) (o : Office) (m : Bool → KV 4 → K) : Prop
    extends Address b o, Markers b m where
  shutter : ∃ g, Shutter b g

/-- The nominations ahead also coincide on current zones.
The new zones (as seen in this step) have strong agreement of scores. -/
structure Return (b b' : Brochure) (o' : Office) : Prop where
  nom (u v) : Set.EqOn (b'.nom v) ((special u o').nom v) (zone u b v 4)
  match_zone (u v) {a} : a ∈ Set.Icc (-10) 8 →
    zone u b' v a = zone u (special u o') v a
  clip_eq (u v x) : clip (cost u b' v x) = clip (cost u (special u o') v x)

end Mail

open Mail

/-! ## Certification -/

section

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista] [T.Glide.Early]
variable [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Script] [Cast] [Relay.Loom] [NomNow]

abbrev Shade.marker [Shade] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (u : Bool) : KV 4 → K :=
  if u then upper else lower

class Postage [Shade] : Prop where
  now [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Scenario.lane = .main → Ready current nowOffice Shade.marker

class Circle [NomNext] : Prop where
  next [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Scenario.lane = .main → Return current ahead nextOffice

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
