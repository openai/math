module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScreenPoint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Pixel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenPolarization
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendTilt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv

/-!
# Screen studio: ray charts and modulation patterns (definitions)

Leading up to `pix` (a Pixel from outgoing frequency, slow payload,
sign and signed A frequency), `front` (geometry for the
conormal solve) and the domains used in the construction.
`Palette` continues with operations from source through calibrated
branch symbol, actual programs and launched displacement.

Geometry on print patch, direction around `pole`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K l)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Parameters

These have a phantom `Tint` parameter for bookkeeping. This lets us
take sequences of parameters while always working with the *same*
nominal frequency exponent. A canvas has a seat for each slot. -/

/-- Aim with a tint tag (`Ready` for estimates). -/
structure Canvas (c : Tint) where
  aim : Aim

/-- Canvas and selected spot index (`Seated` for estimates). -/
structure Seat (c : Tint) where
  page : Canvas c
  j : Fin 3

variable {c : Tint}

abbrev Canvas.seat (p : Canvas c) (j : Fin 3) : Seat c :=
  ⟨p, j⟩

abbrev Seat.aim (q : Seat c) := q.page.aim

abbrev Seat.loom (q : Seat c) := q.aim.loom q.j
abbrev Seat.beam (q : Seat c) := q.loom.beam

/-- Reference unit direction at print vertex. -/
def pole : X 3 := X.cons (-1) 0

/-- Longitudinal frequency. -/
def ell (k : X 3) : ℝ := -k 0

/-- Scale relative to center frequency. -/
def Canvas.lam (p : Canvas c) (k : X 3) := ell k / p.aim.L

abbrev Seat.lam (q : Seat c) := q.page.lam

/-! ## Eikonal

From variables (time, foot, direction), we'll invert in the foot
variable. Then for each seat another chart inverts in time. -/

section
variable {E F : Type}

/-- Change of the last coordinates by `f`. -/
def shear (f : E × F → F) (z : E × F) := (z.1, f z)

/-- Last coordinate of the inverse, localized at `x`. -/
def unshear [NormedAddCommGroup E] [NormedAddCommGroup F] (f : E × F → F) (x y : E × F) :=
  (localInv (shear f) x y).2

end

variable [Epoch]
section
variable [Cur]

section
variable (c : Tint)

/-- Shear from foot to position; time and direction as parameters. -/
def position (p : (ℝ × X 3) × X 3) : X 3 :=
  (Ep.trialRay c.sender (p.2, p.1.2) p.1.1).1

/-- Ray foot on slice, from direction (slice spatial covector) and event. -/
def foot (p : X 3 × X 4) : X 3 :=
  unshear (position c) ((0, pole), 0) ((p.2 0, p.1), X.tail p.2)

/-- Eikonal, direction as parameter. -/
def phi (p : X 3 × X 4) : ℝ :=
  foot c p ⬝ᵥ p.1

end

/-! ## Split -/

namespace Seat

variable (q : Seat c)

abbrev xy := q.aim.xy q.j
abbrev time := q.aim.time q.j
abbrev eye (i : Bool) := Ep.sight (q.beam i)

/-- Spot center (as `Aim.center`, using tint tag). -/
def center : X 4 :=
  Ep.trialEvent c.sender q.aim.origin q.time

/-- Carriers and outgoing null covector at the center. -/
def trio : Trio :=
  (Ep.print0 c.sender q.center, (q.eye false).cov q.center, (q.eye true).cov q.center,
   Ep.trialCov c.sender q.aim.origin q.time)

/-- Two parts of the split. -/
def part : Bool → X 4 :=
  q.trio.part q.xy

/-- Modulation direction on the labels. -/
def dir (i : Bool) : X 3 :=
  (Ep.labelRows (q.beam i) q.center).mv (q.part i)

/-- Geometry for the spot. -/
def blank : Spot where
  loom := q.loom
  probe := c == .Q
  u := q.aim.u q.j
  center := q.center
  fastDir := q.dir
  atoms := 0

def label (i : Bool) := (q.eye i).Y q.center

/-! ## Level parameter for Ret -/

/-- Linear form of A modulation. -/
def imprint (y : X 3) : ℝ :=
  q.dir false ⬝ᵥ (y - q.label false)

/-- Level (screen at 0). -/
def s (x : X 4) : ℝ := -q.imprint ((q.eye false).Y x)

/-- Time to level, foot and direction fixed. -/
def level (p : Ray.Phase 3 × ℝ) : ℝ :=
  q.s (Ep.trialEvent c.sender p.1 p.2)

/-- Level to time. -/
def moment : Ray.Phase 3 × ℝ → ℝ :=
  unshear q.level (q.aim.origin, q.time)

/-- Event from ray and level. -/
def hit (p : Ray.Phase 3 × ℝ) : X 4 :=
  Ep.trialEvent c.sender p.1 (q.moment p)

/-- Event at given level on ray. -/
def ray (p : (X 3 × X 4) × ℝ) : X 4 :=
  q.hit ((foot c p.1, p.1.1), p.2)

/-- Ret geometry for the outgoing mode. -/
def front (k : X 3) : Ret.Front where
  center := q.center
  L := ell k
  q := (Ep.nom c.sender).p.prin
  phase x := phi c (Aim.dir k, x)
  s := q.s
  ray p := q.ray ((Aim.dir k, p.1), p.2)

/-! ## B-label programming -/

/-- Label and level. -/
def record (x : X 4) := ((q.eye true).Y x, q.s x)

/-- Event from label and level. -/
def recover : X 3 × ℝ → X 4 :=
  localInv q.record q.center

/-- Eikonal in label and level coordinates. -/
def theta (p : (X 3 × X 3) × ℝ) : ℝ :=
  phi c (p.1.1, q.recover (p.1.2, p.2))

/-- B modulation: the eikonal on the screen. -/
def beta (p : X 3 × X 3) : ℝ :=
  q.theta (p, 0)

/-- Slice foot corresponding to a point on the screen. -/
def target (p : X 3 × X 3) : X 3 :=
  foot c (p.1, q.recover (p.2, 0))

/-- Modulation minus eikonal, divided by the level. -/
def mu (p : X 3 × X 4) : ℝ :=
  - ∫ t in (0 : ℝ)..1,
    pd (.inr ()) q.theta ((p.1, (q.record p.2).1), t * q.s p.2)

end Seat

/-! ## Pixel

We can use the inverse-graph program directly: B phase `beta`
and slow amplitude `b` (UnitInk) at `target`. -/

def sign (σ : Bool) : ℝ := if σ then 1 else -1

/-- Spatial cutoff of slope d. -/
def mask (d : ℝ) (y₀ y : X 3) : ℝ :=
  Ep.spotMask (K.val ^ d • (y - y₀))

namespace Seat

variable (q : Seat c)

def cut (i : Bool) : X 3 → ℝ :=
  mask (c.h / 2) (q.label i)

/-- Interaction ingredient. A frequency ratio ν, in units of ℓ, **signed**.
Geometry estimates for any ν of Mag 0, arbitrary σ; programs use ν of sign σ. -/
def pix (k : X 3) (b : Glyph) (σ : Bool) (ν : ℝ) : Pixel where
  base := q.blank
  sign := σ
  L := ell k
  ω
    | false => sign σ * (ell k * ν) / K.val ^ c.x
    | true => ell k / K.val ^ c.x
  beta
    | false => fun y => ν * q.imprint y
    | true => fun y => q.beta (Aim.dir k, y)
  amp
    | false => fun y => q.cut false y
    | true => fun y => q.cut true y • b (q.target (Aim.dir k, y))

end Seat

end

/-! ## Reference -/

/-- Branch scope (also `Tint.scope` on the statement side). -/
def scope (c : Tint) : Scope := ⟨K, c.r⟩

/-- Time-zero slice (also `Aim.slice`). -/
def slice (z : Z3) : Z4 := (X.cons 0 z.1, z.2)

/-- Reference phase point. -/
def vertex : Z4 := (0, pole)

section
variable [Cur]

/-- Glass of the reference setting. -/
def refGlass (c : Tint) : Glass := Ep.printGlass c.sender 0 0

/-- Reference trio (depends only on hardware). -/
abbrev Seat.ref (q : Seat c) : Trio := Ep.baseTrio q.loom

/-- Frozen leading polarization. -/
def Seat.pol (q : Seat c) : X 2 :=
  q.ref.pol q.xy (refGlass c) vertex

end

/-! ## Working domains -/

structure Ready (p : ℋ (Canvas c)) : Prop extends Aim.Valid p.aim c

structure Seated (q : ℋ (Seat c)) : Prop extends Ready q.page where
  mem : Ev (q.j ∈ q.aim.slots)

/-- Slightly wider frequency band, stable under fine shifts. -/
structure Wide (p : ℋ (Canvas c)) (k : ℋ (X 3)) : Prop extends Ready p where
  within : ∃ b : ℝ, b < 1/4 ∧ Ev (|p.lam k - 1| ≤ b)
  angle : K.Bd (-c.h) (Aim.dir k - p.aim.w)

/-- Spatial localization for principal estimates. -/
def Near (p : ℋ (Canvas c)) (z : ℋ (X 3)) : Prop :=
  K.Bd (-c.h) (z - p.aim.z)

/-- Spatial localization for calibration. -/
def Plateau (p : ℋ (Canvas c)) (z : ℋ (X 3)) : Prop :=
  K.Fine c.h (z - p.aim.z)

/-- Symbol domain. -/
def Region (p : ℋ (Canvas c)) (z : ℋ Z3) : Prop :=
  Ret.Small z.1 ∧ Wide p z.2

def radial : PlotKind → ℝ → ℝ
  | .arc => fun _ => 1
  | .laur => id

/-- Frequency paths through near shifts and radial dilation. -/
structure Tune (p : ℋ (Canvas c)) (m : PlotKind) (k : ℋ (ℝ → X 3)) : Prop where
  wide (t : ℋ ℝ) (ht : K.PlotDom m t) : Wide p (k t)
  plot : K.Plot m k
  close : ∃ d > c.h, ∀ t : ℋ ℝ, K.PlotDom m t →
    K.Bd (c.x - d) (k t - radial m t • k 1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tame payload. -/
def UnitInk (c : Tint) (b : ℋ (X 3 → E)) : Prop :=
  ∀ x : ℋ (X 3), K.Sym c.h 0 b x

structure InkPath (c : Tint) (m : PlotKind) (b : ℋ (ℝ → X 3 → E)) : Prop where
  unit (t : ℋ ℝ) (ht : K.PlotDom m t) : UnitInk c (b t)
  plot (x : ℋ (X 3)) : K.Plot m (fun t => b t x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
