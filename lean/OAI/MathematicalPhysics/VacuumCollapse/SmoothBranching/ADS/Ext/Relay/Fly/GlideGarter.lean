module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lining

/-!
# Sharp rates for the glider connector pencils

Cf. ADS rgeo, and `Stagecast.Snug`, `Stagecast.Spark.Criteria` for
lens-side motion tests.

Here we target those motion requirements at launch paths in our
labels. The probes for sharp rates are confined to quiet water:
we even have the stationary metric through an entire collar around
each launch depth.

* Needn't assume stationarity in any preassigned region.
* Needn't assume any motion of the spectating parameter at all.

Here we work before breeze (before applying an isometry to the pencil),
so we can target paths with *small* motion in Killing labels. The
later application will vary the breeze discontinuously; only a reference
label path there will have these rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Stage Silo Stave T.Glide

variable [Request] [Design] [Forecast] [Block] [PiecerAll]

section
variable [Zoom]

def height (a : Take) (z : Coord K) := (pair a z).1

/-- Path criterion for the sharp rate probes. -/
structure Slim (a : Take) (p : ℝ) (v : K → K) (z : Spark.Label) : Prop where
  labels : Spark.Soft p z
  ratio : Spark.Soft p (fun u => height a (z u) / height a (z 0))
  pos : 0 < height a (z 0)
  quiet (u) : u ∈ delta → ∀ x, |a.b.hall.level x| ≤ 1.1 * height a (z u) →
    a.b.nom (v u) x = a.b.hall.ann.gCart x

structure Pinned (a : Take) (t : Toll) (e : Bool) (v : K → K) (z : Spark.Label) : Prop
    extends Slim a (5 * t.cap) v z where
  seed : ∃ u ∈ delta, Bright ((a.half e (v u)).haze a.short (z u))

/-- The sharper movement estimates and pose requirements for wings. -/
structure Firm (t : Toll) (f : K → Half K) (z : Spark.Label) : Prop where
  norm : Spark.Certain 0 (fun u => (f u).shot.norm (z u))
  time : Spark.Certain t.wide (fun u => (f u).shot.time (z u))
  rate : Spark.Certain t.wide (fun u => (f u).shot.rate (z u))
  tilt : Spark.Moves t.wide (fun u => (f u).shot.tilt (z u))
  gain : Spark.Moves t.wide (fun u => (f u).shot.gain (z u))
  sep : Spark.Certain t.wide (fun u => (f u).shot.separation (z u))
  pointers : Spark.Moves (3 * t.cap) (fun u => pointers (f u).shot (z u))

structure Bound (a : Take) (t : Toll) : Prop where
  firm {e v z} : Pinned a t e v z →
    let f := a.half e ∘ v
    Hazy (a.gear t) f a.short z ∧ Firm t f z
  along {e v z} : Slim a (40 * a.b.slip.dialPrices.Δ) v z →
    let f := a.half e ∘ v
    (∀ u ∈ delta, 9/10 ≤ (f u).ink (z u)) →
    Lens.Shot.Along {a.gear t with cap := 0} (fun u => (f u).shot) z

end

variable [Aperture] [Vista] [Bell] [Rider]

/-- Sharp rate contract. -/
class Garter : Prop where
  bound [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} {a : Take}
    {t : Toll} :
    p.OK → s.OK p → a.role = .fly → a.At s t → Bound a t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
