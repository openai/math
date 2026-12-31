module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# Short chord charts

Vocabulary for the actuator geometry of annular G waves. See ADS `dann`
for short chords and the G grids; also `bchirp` for calibration.

A `Spindle` carries the geometry for a whole color: numerous widely
separated families treated under a single chart and slope convention.
It includes a `Wing` (as used for ordinary actuators) calibrated with
the metric scaled to pocket units. Two labels are affine in pocket
coordinates at launch; launch sections can
also be recovered from the labels. This makes deck changes and chirp
calibrations simple even in a very fine array of apertures. Here only
the data structures, fixed readings, and the type of a supplier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide DSL

/-- The geometry of a coil of short chord sectors.

With positive light, in pocket coordinates T,Z,x,Y, launch is
on a section Y = center. Labels are a phase u and two affine screen labels
made from Z,x. We offset the second screen label by the center,
keeping sectors apart. The centers inhabit a lattice (not necessarily
occupied everywhere). The chart position as usual is Cartesian; its
pocket position is `play`. The wing calibration is for pocket units
and the tile and mesh slots needn't be prepared.
-/
structure Spindle (R : Type) where
  wing : Wing R
  play : Coord R → Vec R
  center : Launch R → R
  /-- Starting depth x at launch. -/
  crest : Launch R → R
  /-- Optical slope in Z. -/
  azim : Launch R → R
  /-- Upper triangular screen label map on Z,x. -/
  tilt : Launch R → Matrix (Fin 2) (Fin 2) R
  first : R
  step : R

/-- Supplier of G palette geometry. The arguments are
 * annulus,
 * era dial (associated to the apron being prepaid),
 * chord length (so its square is a depth unit),
 * color seat,
 * pitch coefficient.
-/
class Camera where
  spool : Ann ℝ → Dial ℝ → ℝ → Fin 65536 → ℝ → Spindle ℝ

variable [Zoom]

structure Spindle.Renders (s : Spindle K) (r : Hy (Spindle ℝ)) : Prop where
  wing : s.wing.Renders r.wing
  play : Models s.play r.play
  center : Models s.center r.center
  crest : Models s.crest r.crest
  azim : Models s.azim r.azim
  tilt : Models s.tilt r.tilt
  first : Reads s.first r.first
  step : Reads s.step r.step

/-! ## Fixed choices of lifted data

We use shadow functions for actual K-data. Equalities with the intended
data follow from rendering. In particular the choice is deterministic
on the raw ingredients. -/

omit [Zoom] in
private theorem aligned {A B R S : Type} [Reps A R] [Reps B S] [Zero B]
    {f : A → B} {g : Hy (R → S)}
    (h : Models f g) : shadowExt g = f :=
  funext fun a => readExt_eq (h (Set.mem_univ a) (Reads.rep a))

open Function (curry uncurry)

@[no_expose] def chartShadow (r : Hy (Chart ℝ)) : Chart K where
  pos := shadowExt r.pos
  back i := shadowExt (r.back i)
  share i := shadowExt (r.share i)
  light := shadowExt r.light
  pad := shadowExt r.pad

theorem chartShadow_congr {r t : Hy (Chart ℝ)} (h : Ev (r = t)) :
    chartShadow r = chartShadow t := by
  simp only [chartShadow]
  congr 1
  all_goals
    first
    | apply funext; intro i; apply shadowExt_congr
    | apply shadowExt_congr
    exact h.mono (by intro j e; rw [e])

theorem chartShadow_eq {r : Hy (Chart ℝ)} {s : Chart K} (h : s.Renders r) :
    chartShadow r = s := by
  unfold chartShadow
  cases s
  congr 1
  · exact aligned h.pos
  · exact funext fun i => aligned (h.back i)
  · exact funext fun i => aligned (h.share i)
  · exact aligned h.light
  · exact aligned h.pad

@[no_expose] def warpShadow (r : Hy (Warp ℝ)) : Warp K where
  slope := shadowExt r.slope
  aff := shadowExt r.aff
  g := shadowExt r.g
  plus := shadowExt r.plus
  minus := shadowExt r.minus

theorem warpShadow_congr {r t : Hy (Warp ℝ)} (h : Ev (r = t)) :
    warpShadow r = warpShadow t := by
  simp only [warpShadow]
  congr 1
  all_goals
    apply shadowExt_congr
    exact h.mono (by intro j e; rw [e])

theorem warpShadow_eq {r : Hy (Warp ℝ)} {s : Warp K} (h : s.Renders r) :
    warpShadow r = s := by
  unfold warpShadow
  cases s
  congr 1
  · exact aligned h.slope
  · exact aligned h.aff
  · exact aligned h.g
  · exact aligned h.plus
  · exact aligned h.minus

@[no_expose] def wingShadow (r : Hy (Wing ℝ)) : Wing K where
  chart := chartShadow r.chart
  warp := warpShadow r.warp
  leg := shadowExt r.leg
  theta := shadowExt r.theta
  shine := shadowExt r.shine
  canvas := shadowExt r.canvas
  hinge := shadowExt r.hinge
  skew := curry (shadowExt (uncurry r.skew))
  unskew := curry (shadowExt (uncurry r.unskew))
  drift := curry (shadowExt (uncurry r.drift))
  undrift := curry (shadowExt (uncurry r.undrift))
  knit := shadowExt r.knit
  fine := shadowExt r.fine
  u := curry (shadowExt (uncurry r.u))
  q := shadowExt r.q
  p := shadowExt r.p
  w := curry (shadowExt (uncurry r.w))
  pol := curry (shadowExt (uncurry r.pol))

theorem wingShadow_congr {r t : Hy (Wing ℝ)} (h : Ev (r = t)) :
    wingShadow r = wingShadow t := by
  simp only [wingShadow]
  congr 1
  all_goals
    first
    | apply chartShadow_congr
    | apply warpShadow_congr
    | apply congrArg curry; apply shadowExt_congr
    | apply shadowExt_congr
    exact h.mono (by intro j e; rw [e])

theorem wingShadow_eq {r : Hy (Wing ℝ)} {s : Wing K} (h : s.Renders r) :
    wingShadow r = s := by
  unfold wingShadow
  cases s
  congr 1
  · exact chartShadow_eq h.chart
  · exact warpShadow_eq h.warp
  · exact aligned h.leg
  · exact aligned h.theta
  · exact aligned h.shine
  · exact aligned h.canvas
  · exact aligned h.hinge
  · exact congrArg curry (aligned h.skew)
  · exact congrArg curry (aligned h.unskew)
  · exact congrArg curry (aligned h.drift)
  · exact congrArg curry (aligned h.undrift)
  · exact aligned h.knit
  · exact aligned h.fine
  · exact congrArg curry (aligned h.u)
  · exact aligned h.q
  · exact aligned h.p
  · exact congrArg curry (aligned h.w)
  · exact congrArg curry (aligned h.pol)

@[no_expose] def Spindle.shadow (r : Hy (Spindle ℝ)) : Spindle K where
  wing := wingShadow r.wing
  play := shadowExt r.play
  center := shadowExt r.center
  crest := shadowExt r.crest
  azim := shadowExt r.azim
  tilt := shadowExt r.tilt
  first := readExt r.first
  step := readExt r.step

theorem Spindle.shadow_congr {r t : Hy (Spindle ℝ)} (h : Ev (r = t)) :
    Spindle.shadow r = Spindle.shadow t := by
  simp only [Spindle.shadow]
  congr 1
  all_goals
    first
    | apply wingShadow_congr
    | apply readExt_congr
    | apply shadowExt_congr
    exact h.mono (by intro j e; rw [e])

theorem Spindle.shadow_eq {r : Hy (Spindle ℝ)} {s : Spindle K} (h : s.Renders r) :
    Spindle.shadow r = s := by
  unfold Spindle.shadow
  cases s
  congr 1
  · exact wingShadow_eq h.wing
  · exact aligned h.play
  · exact aligned h.center
  · exact aligned h.crest
  · exact aligned h.azim
  · exact aligned h.tilt
  · exact readExt_eq h.first
  · exact readExt_eq h.step

@[no_expose] def sailShadow (r : Hy (Sail ℝ)) : Sail K where
  flag := shadowExt r.flag
  freq := shadowExt r.freq

theorem sailShadow_congr {r t : Hy (Sail ℝ)} (h : Ev (r = t)) :
    sailShadow r = sailShadow t := by
  simp only [sailShadow]
  congr 1
  all_goals
    apply shadowExt_congr
    exact h.mono (by intro j e; rw [e])

theorem sailShadow_eq {r : Hy (Sail ℝ)} {s : Sail K} (h : s.Renders r) :
    sailShadow r = s := by
  unfold sailShadow
  cases s
  congr 1
  · exact aligned h.flag
  · exact aligned h.freq

@[no_expose] def staveShadow (r : Hy (Stave ℝ)) : Stave K where
  tiled := letI : Zero Bool := ⟨false⟩; readExt r.tiled
  port := readExt r.port
  sail := sailShadow r.sail
  wing i := wingShadow (r.wing i)

theorem staveShadow_congr {r t : Hy (Stave ℝ)} (h : Ev (r = t)) :
    staveShadow r = staveShadow t := by
  let : Zero Bool := ⟨false⟩
  simp only [staveShadow]
  congr 1
  all_goals
    first
    | apply sailShadow_congr
    | apply funext; intro i; apply wingShadow_congr
    | apply readExt_congr
    exact h.mono (by intro j e; rw [e])

theorem staveShadow_eq {r : Hy (Stave ℝ)} {s : Stave K} (h : s.Renders r) :
    staveShadow r = s := by
  unfold staveShadow
  cases s
  congr 1
  · let : Zero Bool := ⟨false⟩
    exact readExt_eq h.tiled
  · exact readExt_eq h.port
  · exact sailShadow_eq h.sail
  · exact funext fun i => wingShadow_eq (h.wing i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
