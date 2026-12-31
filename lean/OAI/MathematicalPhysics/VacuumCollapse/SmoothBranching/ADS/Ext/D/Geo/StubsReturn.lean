module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Coil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Inputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial

/-!
# Returning to a coil

Rotation and cropping criteria for a coil (ADS `dann`). We will use
staves whose two wings are prepared as coils, and apply the local
criteria for comparing pens along the ruling and with their slope samples.

* Time translation and axial rotation preserve light. We also have the
  full wing match (including the mesh) for a discrete subgroup.
* If a coil has a partner using the reversal, we get the full wing match
  under that motion.
* For a comparison involving different depth tapers we give a criterion
  for a local match, through samples as required for blank transactions.
  It uses closure under movements towards the switch and that the area
  of interest avoids the taper depths.

Here the comparisons are before any spectator-dependent rotations.
But we also give quality after such rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL
open Rotate

namespace Coil
variable [Zoom]

/-- The set of interest is closed towards the switch along rulings
through flash points. -/
def Closed (c : Coil) (U : Set K4) : Prop :=
  ∀ ⦃a s⦄, Flash c.wing a → c.wing.chart.pos a ∈ U → Trail c.wing a s →
    c.wing.chart.pos (a.1, s) ∈ U

/-- Depth lower bound at bright light in the set of interest,
with pitch margin. -/
def HighZone (c : Coil) (pitch : ℝ) (d : K) (U : Set K4) : Prop :=
  ∀ ⦃a⦄, Stave.Bright (c.wing.chart.light a) → c.wing.chart.pos a ∈ U →
    ∀ ⦃x⦄, High pitch (x - c.depth a) → d ≤ x

/-- Wing geometry match. -/
structure Faces (c d : Coil) (pitch : ℝ) (U : Set K4) (i : Iso) (full : Bool) : Prop where
  wing (offsets) : Rotate.WingMatch pitch c.ratio offsets U i full c.wing d.wing
  light : Rotate.LightMatch i U c.wing.chart d.wing.chart

/-! ## Stationary slides

Exact marker and warp identities across arbitrary ruling distances.
For geometry, work on the short windows. -/

variable (c : Coil)
open scoped Matrix

def moveLabel (l : Launch K) (t z : K) : Launch K :=
  l + c.spindle.delta (c.spindle.center l) t z

def move (a : Coord K) (t z : K) : Coord K :=
  (c.moveLabel a.1 t z, a.2)

/-- Spacetime motion corresponding to a slide by pre-reversal pocket
time t and longitude z. -/
def az (t z : K) : Iso :=
  let e : K := if c.rev then -1 else 1
  Iso.az (e * t * c.b.pocketUnit * c.b.red) (e * z * c.b.pocketUnit / 3)

structure LongRoll (a b : Coord K) : Prop where
  pure : c.Pure b.1
  center : c.spindle.center b.1 = c.spindle.center a.1
  crest : c.spindle.crest b.1 = c.spindle.crest a.1
  shine : c.wing.shine b.1 = c.wing.shine a.1
  light : c.wing.chart.light b = c.wing.chart.light a
  canvas : c.wing.canvas b = c.wing.canvas a
  hinge : c.wing.hinge b = c.wing.hinge a
  slope : c.wing.warp.slope b = c.wing.warp.slope a
  aff : c.wing.warp.aff b = c.wing.warp.aff a
  g : c.wing.warp.g b = c.wing.warp.g a
  leg : c.wing.leg b = c.wing.leg a
  plus : c.wing.warp.plus b = c.wing.warp.plus a
  minus : c.wing.warp.minus b = c.wing.warp.minus a

structure Roll (t z : K) (a b : Coord K) : Prop extends c.LongRoll a b where
  wavy : c.Wavy b
  play : c.spindle.play b = slide t z (c.spindle.play a)
  pos : c.wing.chart.pos b = (c.az t z).pos (c.wing.chart.pos a)
  dif_pos (u) : difZ c.wing.chart.pos b u = (c.az t z).m *ᵥ difZ c.wing.chart.pos a u
  jac (s) : c.wing.jac s b = (c.az t z).m * c.wing.jac s a
  w (s) : c.wing.w s b = c.wing.w s a
  pol (s) : c.wing.pol s b = c.wing.pol s a

end Coil

class Return : Prop where
  breeze_legal [Zoom] {c : Coil} (hc : c.Tuned) {r} (hr : c.Fits r)
    {g : K4 → Wing.M4} (hg : ∀ x, Stave.Bright (c.wing.chart.pad x) → g x = c.model x)
    (i : Iso) : (Breeze.wing i c.wing).Legal r (Breeze.base i g)
  breeze_quality [Zoom] {c : Coil} (hc : c.Tuned) {r} (hr : c.Fits r) :
    Wing.Quality r (fun v : Fin 3 → K => Breeze.wing (Iso.az (v 0) (v 1)) c.wing)
  breeze_chart [Zoom] {c : Coil} (hc : c.Tuned) {w} (hw : c.Clear w) :
    Chart.Quality w (1000 * c.cost)
      (fun v : Fin 3 → K => Breeze.chart (Iso.az (v 0) (v 1)) c.wing.chart)

  light_az [Zoom] {c : Coil} (hc : c.Tuned) (t z : K) :
    Rotate.LightMatch (Iso.az t z) Set.univ c.wing.chart c.wing.chart

  faces_az [Zoom] {c : Coil} (hc : c.Tuned)
    {pitch : ℝ} (hp : 2 * c.fee ≤ pitch)
    {t z : K} (ht : IntK (t / (2 * K.pi))) (hz : IntK (c.mz * z / (2 * K.pi))) :
    c.Faces c pitch Set.univ (Iso.az t z) true

  faces_flip [Zoom] {c d : Coil} (hc : c.Tuned) (hd : d.Tuned)
    (hpat : c.toPattern = d.toPattern) (hthread : c.toThread = d.toThread)
    (hpart : c.Partners d) {pitch : ℝ} (hp : 2 * c.fee ≤ pitch)
    (ht : c.taper = d.taper) (hr : c.rev ≠ d.rev) :
    c.Faces d pitch Set.univ Iso.rev true

  faces_crop [Zoom] {c d : Coil} (hc : c.Tuned) (hd : d.Tuned)
    (hpat : c.toPattern = d.toPattern) (hthread : c.toThread = d.toThread)
    (hpart : c.Partners d) {pitch : ℝ} (hp : 2 * c.fee ≤ pitch)
    (hr : c.rev = d.rev)
    {U : Set K4} (hcU : c.Closed U) (hdU : d.Closed U)
    (hcx : c.HighZone pitch (max c.taper.hi d.taper.hi) U)
    (hdx : d.HighZone pitch (max c.taper.hi d.taper.hi) U) :
    c.Faces d pitch U Iso.ident false

  exists_az [Zoom] {c : Coil} (hc : c.Tuned) (t z : K) :
    ∃ u v, c.az u v = Iso.az t z

  move_add [Zoom] {c : Coil} (hc : c.Tuned) {l} (hl : c.Pure l) (t z u v : K) :
    c.moveLabel (c.moveLabel l t z) u v = c.moveLabel l (t + u) (z + v)

  roll [Zoom] {c : Coil} (hc : c.Tuned) {a} (ha : c.Wavy a) (t z : K) :
    c.Roll t z a (c.move a t z)
  roll_long [Zoom] {c : Coil} (hc : c.Tuned) {a : Coord K} (ha : c.Pure a.1) (t z : K) :
    c.LongRoll a (c.move a t z)

  duplicate [Zoom] {c : Coil} (hc : c.Tuned) {a b}
    (ha : 0 < c.wing.chart.light a) (hb : 0 < c.wing.chart.light b)
    (e : c.wing.chart.pos b = c.wing.chart.pos a) :
    ∃ z, Turn (z * c.b.pocketUnit / 3) ∧ b = c.move a 0 z

namespace Coil.Tuned
export Return (breeze_legal breeze_quality breeze_chart light_az faces_az faces_flip faces_crop
  exists_az move_add roll roll_long duplicate)
end Coil.Tuned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
