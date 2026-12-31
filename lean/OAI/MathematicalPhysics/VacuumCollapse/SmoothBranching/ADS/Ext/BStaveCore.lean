module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chart
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stave: geometry data for a WKB pen

See ADS breact, *Replacing a congruence by optical patches*, *Full tiles
and strips*, and bchirp, *The phases of a single family*.

A stave will carry the oscillations for a pencil (one pen or color).
It has two wings (either may be empty), each with its own chart of
spacetime, and can be used tiled or untiled. The central congruence may
twist. In the tiled case we'll use just a **strip**: there is one tile
phase, and we use optical building blocks within the periods of that phase.
A stave knows the geometry, but not e.g. the programs for the waves to be
played on the stave or even their full phases.

## The diagrams

* Each wing has **core coordinates** `a = (l,s)`, launch and ruling time,
  giving spacetime position `Z(a)` (the chart).
* It also has **patch coordinates** `(λ,a)`: a periodic variable (strip
  label offset) and a copy of the core coordinates. Spacetime position is
  `hit λ a`, defined using a change of variables into the core chart with
  very small displacement.
* Write `θ(l)` for a phase which transported to `Z(a)` agrees up to sign
  with the tile phase (including the frequency factor; measured in turns,
  mod 1). On the wing all phase conventions are relative to its sign `ε`.
  A physical field has a tile-clock shift `t`, also in turns.
  The physical leaf in patch coordinates is `λ = θ(l) + ε t`, so
  differentiation costs a tile frequency. Inversion:
  if
    * `b` = the core coordinates of `(λ,a)`, so `Z(b) = hit λ a`,
    * `z = send λ b` = `λ + θ(b.1) - θ(l)`,

  then the leaf condition is `z = θ(b.1) + ε t`. There are data for
  recovering `λ` and `a` from `(z,b)`.
  There's a positive port for `λ`, say `0 < λ < L` mod 1,
  mapping into the positive half-circle for `z`. Thus the two wings can
  share a pad without their active oscillations coinciding.
* In the port, on the patch leaf, there are **Rosen coordinates**:
  change `l₀` to an eikonal `u(λ,l)`, dual to minus the ruling
  direction. In particular the patch rulings are affinely parametrized null
  geodesics. At strip label zero, they recover all the core rulings. The
  affine coordinate (`s`) needs to be deck-compatible; the eikonal may have
  jumps between lifts of a point.
* Untiled pen: dummy `λ`, whole period open, no difference core/patch.
  If using two wings their pads need to be disjoint.

The definitions are for total functions, not local domains. Diagram
properties are needed only with a margin of chart validity. Even the deck
treatment need not require global group actions. Some functions, like
unwrapped phases, can grow indefinitely.

## Further data

* Aperture signals. `shine` is a launch footprint, `canvas` for how far
  to propagate. `hinge` indicates an interval used as the switch for ruling
  primitives; we specify the unit integral density by *giving* its primitive.
* The chart has a slope warp. It's calibrated against the primitive of
  half the inverse Rosen screen metric on the zero-label rulings. This gives
  a convex-phase signature **independent of strip offset**. With tile pitch
  small compared with the inverse chirp bandwidth, this will suffice even
  on the nearby patch rulings.
* Auxiliary `Sail` area to carry tile oscillations. Also a type for
  synthetic data `Mast`, including tile characters; these data may vary
  for different uses of the same stave.

This file: data, some functions of the data (including the pose matrices),
and representation relations. Laws of these data are separate hypotheses;
we work in the zoom for them, but the data can be rendered over the reals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL Ultra ZoomCalc

/-- Data for the sail area. `freq` is a covector (tile frequency in turns). -/
structure Sail (A : Type) where
  flag : (Fin 4 → A) → A
  freq : (Fin 4 → A) → Fin 4 → A

/-- Wing data. See diagrams above. -/
structure Wing (A : Type) where
  chart : Chart A
  warp : Warp A
  /-- Primitive of warp function `g` (Legendre value), in slope coordinates. -/
  leg : Coord A → A
  theta : Launch A → A
  shine : Launch A → A
  canvas : Coord A → A
  hinge : Coord A → A
  /-- Displacement for `enter`, patch to core. -/
  skew : A → Coord A → Coord A
  unskew : A → Coord A → Coord A
  /-- Displacement for `send`, at core coordinates. -/
  drift : A → Coord A → A
  undrift : A → Coord A → A
  /-- Coordinates for a fine mesh on launch space. -/
  knit : Launch A → Launch A
  /-- Correction for rounding the mask phase. -/
  fine : Launch A → A
  u : A → Launch A → A
  /-- Calibration matrix for `g`. -/
  q : Launch A → Matrix (Fin 2) (Fin 2) A
  /-- Calibration matrix for `slope * g - leg`. -/
  p : Launch A → Matrix (Fin 2) (Fin 2) A
  /-- Primitive of half the inverse screen metric. -/
  w : A → Coord A → Matrix (Fin 2) (Fin 2) A
  /-- Parallel orthonormal dyad (columns). -/
  pol : A → Coord A → Matrix (Fin 2) (Fin 2) A

/-- Geometry data for the pen, **one snapshot**. -/
structure Stave (A : Type) where
  tiled : Bool
  /-- Port length. -/
  port : A
  sail : Sail A
  wing : Bool → Wing A

/-- Synthetic data, separate from `Stave`. The marker here can be
narrower than the actual sail flag. `tile k`, for relevant integers k,
is for playback with shift `t` as `tile k x * KC.wave (k*t)`. -/
structure Mast [Zoom] where
  mark : K4 → K
  tile : K → K4 → KC

/-! ## Functions of the data

Use an optional floor in divisions, useful for rendering expressions over
the reals. Where used with positive floor in zoom laws, the intention is
that it will have no effect in the valid region. We don't rely on global
smoothness of such an operation.
-/

section
variable {A : Type} [Field A] [LinearOrder A]

/-- Reciprocal clipped at `δ`. -/
def clipInv (δ t : A) : A := t / max (t ^ 2) (δ ^ 2)

/-- Inverse with clipping on determinant. -/
def clipMat {n : Type} [Fintype n] [DecidableEq n] (δ : A)
    (m : Matrix n n A) : Matrix n n A :=
  clipInv δ m.det • m.adjugate

variable [IsStrictOrderedRing A]

theorem clipInv_of_le {δ t : A} (h : |δ| ≤ |t|) : clipInv δ t = t⁻¹ := by
  rw [clipInv, max_eq_left (sq_le_sq.mpr h)]
  by_cases e : t = 0
  · simp [e]
  · field_simp

theorem clipMat_of_le {n : Type} [Fintype n] [DecidableEq n] {δ : A} {m : Matrix n n A}
    (h : |δ| ≤ |m.det|) : clipMat δ m = m⁻¹ := by
  rw [clipMat, clipInv_of_le h, Matrix.inv_def, Ring.inverse_eq_inv]

@[simp] theorem clipInv_zero_floor (t : A) : clipInv 0 t = t⁻¹ :=
  clipInv_of_le (by simp)

@[simp] theorem clipMat_zero_floor {n : Type} [Fintype n] [DecidableEq n] (m : Matrix n n A) :
    clipMat 0 m = m⁻¹ :=
  clipMat_of_le (by simp)

end

namespace Wing

section
variable {A : Type} [Field A]

/-- Orientation of wing relative to the tile phase: positive on the
first wing (`false`). -/
def sign : Bool → A
  | false => 1
  | true => -1

variable (w : Wing A)

/-- Patch to core (at fixed offset). -/
def enter (lam : A) (a : Coord A) : Coord A :=
  a + w.skew lam a

/-- Core to patch (at fixed offset). -/
def leave (lam : A) (a : Coord A) : Coord A :=
  a + w.unskew lam a

/-- Spacetime position of patch point. -/
def hit (lam : A) (a : Coord A) : Fin 4 → A :=
  w.chart.pos (w.enter lam a)

/-- Offset to tile reading (at fixed core point; sign relative to this wing). -/
def send (lam : A) (a : Coord A) : A :=
  lam + w.drift lam a

/-- Tile reading to offset. -/
def recv (z : A) (a : Coord A) : A :=
  z + w.undrift z a

/-- Clock shift to offset, at fixed core point.
Supply `e`, the index of the wing in its stave. -/
def read (e : Bool) (clk : A) (a : Coord A) : A :=
  w.recv (w.theta a.1 + sign e * clk) a

/-- Mask phase (turns) with the specified ratio to optical phase. -/
def mask (ratio lam : A) (l : Launch A) : A :=
  ratio * w.u lam l + w.fine l

end

/-! ### Pose

Matrix indices `Fin 4`, Rosen order `(u,y₁,y₂,s)`. Before adapting to
Rosen coordinates these are `(l₀,l₁,l₂,s)`.
-/

/-- Screen indices inclusion. -/
def ys (i : Fin 2) : Fin 4 := i.succ.castSucc

variable [Zoom]

/-- Square 4x4 matrices, real scalars of the zoom. -/
abbrev M4 := Matrix (Fin 4) (Fin 4) K

/-- Square 2x2 matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) K

/-- Coordinate direction. -/
def unit (i : Fin 4) : Coord K :=
  (fun j => if j.castSucc = i then 1 else 0, if 3 = i then 1 else 0)

variable (w : Wing K)

/-- Differentiation on a patch leaf: directions in offset × patch coordinates. -/
def direction (a : Coord K) (i : Fin 4) : K × Coord K :=
  (difZ w.theta a.1 (unit i).1, unit i)

/-- Derivative of position along patch leaf. -/
def jac (lam : K) (a : Coord K) : M4 :=
  Matrix.of fun i j =>
    difZ (fun z : K × Coord K => w.hit z.1 z.2) (lam, a) (w.direction a j) i

/-- Derivative of optical phase along patch leaf. -/
def opt (lam : K) (a : Coord K) : K4 :=
  fun j => difZ (fun z : K × Coord K => w.u z.1 z.2.1) (lam, a) (w.direction a j)

/-- Change to Rosen components. -/
def adapt (lam : K) (a : Coord K) : M4 :=
  Matrix.of fun i j => if i = 0 then w.opt lam a j else if i = j then 1 else 0

/-- Rosen frame in spacetime, as columns. -/
def frame (δ lam : K) (a : Coord K) : M4 :=
  w.jac lam a * clipMat δ (w.adapt lam a)

/-- Pulled metric in Rosen coordinates. -/
def metric (g : K4 → M4) (δ lam : K) (a : Coord K) : M4 :=
  let F := w.frame δ lam a
  F.transpose * g (w.hit lam a) * F

/-- Rosen screen metric. -/
def screen (g : K4 → M4) (δ lam : K) (a : Coord K) : M2 :=
  (w.metric g δ lam a).submatrix ys ys

/-- Derivative of knit. -/
def mesh (l : Launch K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => difZ w.knit l (Pi.single j 1) i

end Wing

/-! ## Representation -/

variable [Zoom]

structure DSL.Chart.Renders (c : Chart K) (d : Hy (Chart ℝ)) : Prop where
  pos : Models c.pos d.pos
  back (j) : Models (c.back j) (d.back j)
  share (j) : Models (c.share j) (d.share j)
  light : Models c.light d.light
  pad : Models c.pad d.pad

structure DSL.Warp.Renders (w : Warp K) (v : Hy (Warp ℝ)) : Prop where
  slope : Models w.slope v.slope
  aff : Models w.aff v.aff
  g : Models w.g v.g
  plus : Models w.plus v.plus
  minus : Models w.minus v.minus

structure Sail.Renders (s : Sail K) (t : Hy (Sail ℝ)) : Prop where
  flag : Models s.flag t.flag
  freq : Models s.freq t.freq

structure Wing.Renders (uK : Wing K) (v : Hy (Wing ℝ)) : Prop where
  chart : uK.chart.Renders v.chart
  warp : uK.warp.Renders v.warp
  leg : Models uK.leg v.leg
  theta : Models uK.theta v.theta
  shine : Models uK.shine v.shine
  canvas : Models uK.canvas v.canvas
  hinge : Models uK.hinge v.hinge
  skew : Models (Function.uncurry uK.skew) (Function.uncurry v.skew)
  unskew : Models (Function.uncurry uK.unskew) (Function.uncurry v.unskew)
  drift : Models (Function.uncurry uK.drift) (Function.uncurry v.drift)
  undrift : Models (Function.uncurry uK.undrift) (Function.uncurry v.undrift)
  knit : Models uK.knit v.knit
  fine : Models uK.fine v.fine
  u : Models (Function.uncurry uK.u) (Function.uncurry v.u)
  q : Models uK.q v.q
  p : Models uK.p v.p
  w : Models (Function.uncurry uK.w) (Function.uncurry v.w)
  pol : Models (Function.uncurry uK.pol) (Function.uncurry v.pol)

/-- Representation of a stave over the zoom field by raw staves. -/
structure Stave.Renders (s : Stave K) (t : Hy (Stave ℝ)) : Prop where
  tiled : Reads s.tiled t.tiled
  port : Reads s.port t.port
  sail : s.sail.Renders t.sail
  wing (e) : (s.wing e).Renders (t.wing e)

/-! ## Parameters for the laws

These are external to the data. Think of the gear as fixed across a
whole family in which the stave can vary, e.g. varying an extra spectator.
There can also be more than one gear for the same stave, for instance if
we need to use sharper width estimates. Here consistently `pitch` is the
price of the **wavelength**, `stitch` the price of a **spacing**.
-/

namespace Stave

/-- Parameters for using a stave. -/
structure Gear where
  tiled : Bool
  port : K
  /-- Ratio for the mask phase. -/
  ratio : K
  /-- Base geometry fee. -/
  b : ℝ
  /-- Chart and screen conditioning fee. -/
  η : ℝ
  /-- Warp distortion. -/
  cost : ℝ
  /-- Fee for the strip offset. -/
  offset : ℝ
  /-- Width reserved for tile harmonics. -/
  cap : ℝ
  /-- Pitch (price). -/
  pitch : ℝ
  /-- Mesh spacing (price). -/
  stitch : ℝ

/-- Portal for the pose laws (includes a margin around offset zero). -/
def Gear.portal (r : Gear) : Set K := if r.tiled then Set.Icc (-r.port) r.port else Set.univ

/-- Strip offset band, including all periods. -/
def Gear.band (r : Gear) (lo hi : K) : Set K :=
  if r.tiled then
    {z | ∃ k, IntK k ∧ z - k ∈ Set.Icc (lo * r.port) (hi * r.port)}
  else Set.univ

/-- Tile harmonic within reserve. -/
def Gear.Freq (r : Gear) (k : K) : Prop := IntK k ∧ Price (-r.cap) k

end Stave

/-- Appreciable positive marking level. Used to formulate geometry laws
only where there's a margin from the edge of the chart, mast, etc. -/
def Stave.Bright (t : K) : Prop :=
  ∃ c : ℝ, 0 < c ∧ K.real c ≤ t

/-- Point with mast as high as 1, up to infinitesimal. -/
def Mast.Afloat (m : Mast) (x : K4) : Prop :=
  ∀ c : ℝ, c < 1 → K.real c ≤ m.mark x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
