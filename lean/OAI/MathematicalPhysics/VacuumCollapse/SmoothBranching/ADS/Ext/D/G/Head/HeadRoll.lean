module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spindle

/-!
# Phase roll for transition waves

Data and formulas. Cf. ADS `dann`, F.C2. The hard keys and lexical choices
are in `Lex`. Here:

* `Roll`: data fields; `vertex`, `money`; `music` (additive phase),
  `song` (to work in a secular representative gauge),
* `model`, `base`, `beta`, `listen`, `driver`: algebraic symbols, scales,
  pitches,
* `Plays`: a range predicate. `Satellite`: a more refined condition,
  involving the mask clock **position**,
* `Flute`: recipe interface.

Data and formulas also for rendering. No rendering of restriction predicates
is intended.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo T.Glide
open scoped Matrix

variable [Request] [Design] [Forecast] {m : Menu} {R : Type}

abbrev Two (R : Type) := Fin 2 → R
abbrev Sym (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- Fields used by the hard and mask waves for all colors.

In physical transactions the velocity geometry is very close to planar;
`yaw` is used to open it slightly. The physical and optical transactions use
a chirped payment. We use integer slot indices and an **affine** payment matrix,
so all vertex phases in one pool depend affinely on the slot. Unrounded vertex
phases are formed using velocities `vel`, head weights `ref`, and slot detuning
`repair`. This is followed by rounding of the two period slopes, **coefficientwise**:
the extra phase has coefficients `dot` on launch labels, affine in the slot,
computed for a whole sector of the spindle. The `dot` lookup uses the sector's
center. -/
structure Roll (m : Menu) (R : Type) where
  spindle : Hue m → Spindle R
  /-- Chord length. -/
  dur : Hue m → R
  /-- Radians per turn. -/
  turn : R
  /-- Common small pitch scale (π in F.C2). -/
  pitch : R
  /-- Pitch coefficient. -/
  angle : Hue m → R
  /-- Penrose dilation. -/
  alpha : R
  /-- Positive square root of alpha / pitch. -/
  root : R
  /-- Mask frequency. -/
  soft : Hue m → R
  /-- Base hard frequency in Penrose variables. -/
  n : R
  /-- Tier multiplier (on n). -/
  tier : Hue m → R
  /-- Chirp frequency. -/
  chirp : Hue m → R
  /-- Grid frequency. -/
  mesh : Hue m → R
  /-- Angular frequency defining a time lattice. -/
  time : R
  /-- Subprice infinitesimal. -/
  tau : R
  /-- Hard-digit cutoff parameter for nonstandard digits. -/
  limit : R
  /-- Pool position on mask. -/
  pool : Pool m → R
  /-- Velocity yaw scale. -/
  yaw : R
  /-- Offset scale. -/
  offset : R
  /-- Offset matrix. -/
  shift : Pool m → Sym R
  /-- Chirp calibration matrix. -/
  P : Hue m → Sym R
  /-- Chirp calibration matrix. -/
  Q : Hue m → Sym R
  /-- Velocity. -/
  vel : Pool m → Fin 24 → Two R
  /-- Head weight (conserving, with shim already included). -/
  ref : Pool m → Fin 24 → R
  /-- Two coefficients (constant then linear) for changes in weight
  (including division by hard frequency). -/
  repair : Hue m → Pool m → Fin 24 → Fin 2 → R
  /-- Mask slope corrections (at sector center), in turns. -/
  fix : Hue m → R → Two R
  /-- Two coefficients for the slope corrections (at sector center). -/
  dot : Hue m → Pool m → Fin 24 → Fin 2 → R → Two R
def contract {R : Type} [CommRing R] (w m : Sym R) : R :=
  ∑ i, ∑ j, w i j * m i j

namespace Roll

section

variable (b : Roll m R)

abbrev wing (h : Hue m) : Wing R := (b.spindle h).wing

variable [Field R]

def q : R := b.alpha / b.pitch

def hard (h : Hue m) : R := b.n * b.tier h

def address (h : Hue m) (p : Pool m) (σ : R) : R :=
  b.pool p + σ / b.mesh h

def plot (h : Hue m) (σ : R) : R := σ / (b.tau * b.mesh h)

/-- Matrix paid by summing the vertex phases. Arguments `k t` for multiplicity
and slot moment (thus use `1 σ` to evaluate at slot σ). Only for transactions. -/
def money (h : Hue m) (p : Pool m) (k t : R) : Sym R :=
  b.chirp h • (k • b.P h - b.plot h t • b.Q h) + k • b.shift p

/-- Weight, detuned. -/
def weight (h : Hue m) (p : Pool m) (i : Fin 24) (k t : R) : R :=
  k * b.ref p i + (k * b.repair h p i 0 + t * b.repair h p i 1)

/-- Inputs at a chart point. -/
def packet (h : Hue m) (a : Coord R) : R × Launch R × Sym R :=
  ((b.spindle h).center a.1, a.1, (b.wing h).w 0 a)

def penMask (h : Hue m) (y : R) (l : Launch R) : R :=
  b.soft h * (l 0 + b.pitch * l 1) +
    (b.fix h y 0 * l 0 + b.fix h y 1 * l 1)

/-- Mask phase, in turns. Constant on rulings. -/
def mask (h : Hue m) (l : Launch R) : R :=
  b.penMask h ((b.spindle h).center l) l

def pen (h : Hue m) (p : Pool m) (i : Fin 24) (k t : R) (u : R × Launch R × Sym R) : R :=
  let l := u.2.1
  let w := u.2.2
  let v := b.vel p i
  let d := k • b.dot h p i 0 u.1 + t • b.dot h p i 1 u.1
  b.hard h * b.weight h p i k t *
    (l 0 / b.alpha ^ 2 +
      (v 0 * l 1 + v 1 * l 2) / b.alpha +
      v ⬝ᵥ (w *ᵥ v)) +
    (d 0 * l 0 + d 1 * l 1)

/-- Vertex phase times multiplicity (`k`); `t` is again slot moment. Radians. -/
def vertex (h : Hue m) (p : Pool m) (i : Fin 24) (k t : R) (a : Coord R) : R :=
  b.pen h p i k t (b.packet h a)

/-- Additive representative of a hard phase (radians). -/
def music (h : Hue m) (d : Hard m R) (a : Coord R) : R :=
  ∑ p, ∑ i ∈ vertexSet p,
    b.vertex h p i ((d.knot p).full i) ((d.tick p).full i) a

/-- Representative working also in a secular mode (radians). -/
def song (h : Hue m) (d : Hard m R) (a : Coord R) : R :=
  ∑ p, ∑ i ∈ vertexSet p,
    b.vertex h p i ((d.knot p).fill (d.knot p) i) ((d.knot p).fill (d.tick p) i) a

/-!
## Leading pitches

In a pitch-scaled frame each individual hard color has parabolic leading model.
A normal hard color is represented at the physical frequency `n/alpha²`.
Exceptional hard colors are represented at `q` times that frequency.
The angular velocity relative to the anchor (to leading order) adds d in the axial
direction, where d is the difference of pitch coefficients.

Rosen order: u, screen-Z, screen-X, affine.
-/

/-- A parabolic model, written relative to a frame at pitch difference d.
`z` is the transverse numerator (**not** divided by r). -/
def arc (r : R) (z : Two R) (d : R) : Vec R :=
  ![r, r * d + z 0, z 1, r * d^2 / 2 + d * z 0]

def yawMask (h : Hue m) (c : R) : Vec R :=
  arc 1 ![1,0] (b.angle h - c)

/-- Weighted count at a vertex, using **head** weight. -/
def vote (d : Hard m R) (i : Fin 24) : R :=
  d.label.full i * b.ref d.pool i

def yawHard (h : Hue m) (d : Hard m R) (c : R) : Vec R :=
  let J := vertexSet d.pool
  let r := ∑ i ∈ J, b.vote d i
  let z := ∑ i ∈ J, b.vote d i • b.vel d.pool i
  let u := b.angle h - c
  b.tier h • (if d.exc then arc (r / b.q) z u else arc r 0 u)

def pitchNormal (s : Score m R) (c : R) : Vec R :=
  ∑ h ∈ s.horns, b.yawHard h (s.hard h) c

def pitchExc (s : Score m R) (c : R) : Vec R :=
  ∑ h ∈ s.pegs.filter (fun h => (s.hard h).exc), b.yawHard h (s.hard h) c

def listenMask (h : Hue m) (c : R) : R :=
  (b.turn * b.soft h * b.pitch ^ 2) * b.yawMask h c 3

/-- Physical frequency multiplied by the square of the pitch scale. -/
def phys : R := b.n / b.q ^ 2

/-- Leading through speed for another pitch. Only depends on:

* the knots, in a case with hard colors
* the first color with mask and its harmonic (linearly in it), otherwise. -/
def listen (s : Score m R) (c : R) : R :=
  if s.horns.Nonempty then b.phys * b.pitchNormal s c 3
  else if s.pegs.Nonempty then b.phys * b.q * b.pitchExc s c 3
  else s.mask s.anchor * b.listenMask s.anchor c

/-- For secular modes with masks of another color.
Models a derivative along the anchor ruling. -/
def driver (s : Score m R) : R :=
  s.driver.elim 0 (fun h => s.mask h * b.listenMask h (b.angle s.anchor))

/-! ## Boost data -/

def beta (s : Score m R) : R :=
  match s.pattern with
  | .single => b.alpha
  | .hinge => b.pitch * b.root
  | _ => b.pitch

/-- Signed frequency normalization. -/
def base (s : Score m R) : R :=
  match s.pattern with
  | .single => b.hard s.anchor
  | .many => b.phys
  | .hinge | .choir => b.phys * b.q
  | .soft => b.turn * s.mask s.anchor * b.soft s.anchor * b.pitch ^ 2

/-- Slight adjustment for secular case. This one uses ticks (slot detuning). -/
def ratio (s : Score m R) : R :=
  if s.sec then
    let d := s.hard s.anchor
    b.weight s.anchor d.pool d.vertex 1 d.slot / b.ref d.pool d.vertex
  else 1

def ray (g : Sym R) (v : Two R) : Vec R :=
  ![1, v 0, v 1, (v ⬝ᵥ (g *ᵥ v)) / 2]

def plane (d : Hard m R) (g : Sym R) : Vec R :=
  ∑ i ∈ vertexSet d.pool, b.vote d i • ray g (b.vel d.pool i)

/-- Model momentum; `g` is the anchor's **inverse** screen metric.
Model metric itself is always the plane metric using this screen. -/
def model (s : Score m R) (g : Sym R) : Vec R :=
  let c := b.angle s.anchor
  match s.pattern with
  | .single => b.plane (s.hard s.anchor) g
  | .many => b.pitchNormal s c
  | .hinge => ![b.pitchNormal s c 0, 0, 0, b.pitchExc s c 3]
  | .choir => b.pitchExc s c
  | .soft => ![1,1,0,0]

end

/-! ## Playing ranges -/

section
variable [Zoom]

/-- `f` is the exponent of F at the zoom. -/
def Harmonic (f : ℝ) (h : Hue m) (k : K) : Prop :=
  IntK k ∧ Price (-(f * h.band.cap)) k

def Small (x y : K) : Prop := ∀ ε : ℝ, 0 < ε → |x| ≤ K.real ε * y

/-- Knot and tick bounds for one color. -/
structure Tight (b : Roll m K) (h : Hue m) (d : Hard m K) : Prop where
  int_knot (p i) : IntK (d.knot p i)
  int_tick (p i) : IntK (d.tick p i)
  knot (p i) : Small (d.knot p i) b.limit
  tick (p i) : Small (d.tick p i) (b.tau * b.mesh h * b.limit)
  teeth : d.teeth

def Plays (b : Roll m K) (h : Hue m) (d : Hard m K) : Prop :=
  b.Tight h d ∧ d.Unison

/-- Range for scores. Includes zero. -/
structure Range (b : Roll m K) (f : ℝ) (s : Score m K) : Prop where
  hard (h) : b.Plays h (s.hard h)
  mask (h) : Harmonic f h (s.mask h)

/-- A mask support condition that adds. `ψ` a mask position in turns;
`j` a price, taken higher than the grid cost. -/
def Satellite (b : Roll m K) (j : ℝ) (h : Hue m) (d : Hard m K) (ψ : K) : Prop :=
  b.Tight h d ∧ ∀ p i,
    Price j (KC.wave (d.knot p i * (ψ - b.pool p) - d.tick p i / b.mesh h) - 1)

end

/-! ## Reading -/

variable [Zoom]

structure Renders (b : Roll m K) (r : Hy (Roll m ℝ)) : Prop where
  spindle (h) : (b.spindle h).Renders (r.spindle h)
  dur : Reads b.dur r.dur
  turn : Reads b.turn r.turn
  pitch : Reads b.pitch r.pitch
  angle : Reads b.angle r.angle
  alpha : Reads b.alpha r.alpha
  root : Reads b.root r.root
  soft : Reads b.soft r.soft
  n : Reads b.n r.n
  tier : Reads b.tier r.tier
  chirp : Reads b.chirp r.chirp
  mesh : Reads b.mesh r.mesh
  time : Reads b.time r.time
  tau : Reads b.tau r.tau
  limit : Reads b.limit r.limit
  pool : Reads b.pool r.pool
  yaw : Reads b.yaw r.yaw
  offset : Reads b.offset r.offset
  shift : Reads b.shift r.shift
  P : Reads b.P r.P
  Q : Reads b.Q r.Q
  vel : Reads b.vel r.vel
  ref : Reads b.ref r.ref
  repair : Reads b.repair r.repair
  fix (h) : Models (b.fix h) (r.fix h)
  dot (h p i j) : Models (b.dot h p i j) (r.dot h p i j)

/-- A definite reading. -/
@[no_expose] def shadow (r : Hy (Roll m ℝ)) : Roll m K where
  spindle h := Spindle.shadow (r.spindle h)
  dur := readExt r.dur
  turn := readExt r.turn
  pitch := readExt r.pitch
  angle := readExt r.angle
  alpha := readExt r.alpha
  root := readExt r.root
  soft := readExt r.soft
  n := readExt r.n
  tier := readExt r.tier
  chirp := readExt r.chirp
  mesh := readExt r.mesh
  time := readExt r.time
  tau := readExt r.tau
  limit := readExt r.limit
  pool := readExt r.pool
  yaw := readExt r.yaw
  offset := readExt r.offset
  shift := readExt r.shift
  P := readExt r.P
  Q := readExt r.Q
  vel := readExt r.vel
  ref := readExt r.ref
  repair := readExt r.repair
  fix h := shadowExt (r.fix h)
  dot h p i j := shadowExt (r.dot h p i j)

theorem shadow_congr {r t : Hy (Roll m ℝ)} (h : Ev (r = t)) :
    shadow r = shadow t := by
  simp only [shadow]
  congr 1
  · funext j; apply Spindle.shadow_congr
    exact h.mono (by intro k e; rw [e])
  all_goals
    first
    | apply readExt_congr
    | apply funext; intro; apply shadowExt_congr
    | funext a b c d; apply shadowExt_congr
    exact h.mono (by intro k e; rw [e])

omit [Request] [Design] [Forecast] in
private theorem align {f : K → Two K} {g : Hy (ℝ → Two ℝ)} (h : Models f g) :
    shadowExt g = f :=
  funext fun y => readExt_eq (h (Set.mem_univ y) (Reads.rep y))

theorem shadow_eq {b : Roll m K} {r : Hy (Roll m ℝ)} (l : b.Renders r) :
    shadow r = b := by
  unfold shadow
  cases b
  congr 1
  · exact funext fun i => Spindle.shadow_eq (l.spindle i)
  · exact readExt_eq l.dur
  · exact readExt_eq l.turn
  · exact readExt_eq l.pitch
  · exact readExt_eq l.angle
  · exact readExt_eq l.alpha
  · exact readExt_eq l.root
  · exact readExt_eq l.soft
  · exact readExt_eq l.n
  · exact readExt_eq l.tier
  · exact readExt_eq l.chirp
  · exact readExt_eq l.mesh
  · exact readExt_eq l.time
  · exact readExt_eq l.tau
  · exact readExt_eq l.limit
  · exact readExt_eq l.pool
  · exact readExt_eq l.yaw
  · exact readExt_eq l.offset
  · exact readExt_eq l.shift
  · exact readExt_eq l.P
  · exact readExt_eq l.Q
  · exact readExt_eq l.vel
  · exact readExt_eq l.ref
  · exact readExt_eq l.repair
  · exact funext fun h => align (l.fix h)
  · exact funext fun h => funext fun p => funext fun i => funext fun j => align (l.dot h p i j)

end Roll

/-- Producer of rolls from the annulus and annual parameters,
also taking an axial period multiplier; independent of any state. -/
class Flute where
  punch (m : Menu) : Ann ℝ → Almanac ℝ → ℝ → Roll m ℝ

/-- Definite roll using raw ingredients. -/
def Flute.play [Flute] [Zoom] (m : Menu) (a : Hy (Ann ℝ)) (y : Hy (Almanac ℝ))
    (mzRaw : Hy ℝ) : Roll m K :=
  Roll.shadow (Flute.punch m a y mzRaw)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
