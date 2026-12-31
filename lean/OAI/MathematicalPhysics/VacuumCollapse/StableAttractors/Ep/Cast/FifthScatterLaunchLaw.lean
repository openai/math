module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.FifthScatterPlaneAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

-- internal

/-!
# In-cell principal rule

Specification for the tensor-level, actual-ray calculation of
Beam.6, with LF effect (Beam.7). No tensor splitting or
gauge/helicity assumptions yet. Two calculations:

* Single-input transport in any cell, with LF phase between cuts.
* Row launch (bare row output before wire), integral of plane
  collision with effects of transport, mismatch, LF phase.

Inputs here are displacement profiles,
*as applied* (i.e., already conjugated if appropriate).
Results in `LaunchAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast

set_option autoImplicit false

open scoped Est
open ER Fifth
open scoped Matrix
open Complex (I)

/-- At a gate we compare in an ideal Minkowski coframe. Model covector
`invOmega • orthoᵀ label.cov`; model duct clock-speed
`invOmega² * rate`. -/
structure Frame where
  ortho : X 4 → Mat 4
  invOmega : X 4 → ℝ
  rate : Addr → ℝ

def cis (t : ℝ) : ℂ := Complex.exp (I*t)

variable [Epoch]

section
variable [Cur]

/-- d(clock) on the carrier ray velocity. -/
def speed (d : Duct) (x : X 4) : ℝ :=
  d.k (tensor g0) x 0 / d.speed (d.back x)

/-- LF phase correction per unit clock (first harmonic). -/
def integrand (d : Duct) (f : LF) (x : X 4) : ℝ :=
  K.val / (2 * speed d x) * Raw.quad (f x).1 (d.k (tensor g0) x)

/-- LF phase correction between two clock readings. -/
def shift (d : Duct) (f : LF) (l r : ℝ) (y : X 3) : ℝ :=
  ∫ t in l..r, integrand d f (d.emb (X.cons t y))
end

open Cell (gate)

/-- Coframe estimates to be assumed throughout the gate view. -/
structure Match (g : ℋ Gate) (j : ℋ ℤ) (x : ℋ (X 4)) (A : ℋ Frame) : Prop where
  ortho : K.Bd 0 (A.ortho x)
  det : K.Mag 0 (A.ortho x).det
  invOmega : K.Mag 0 (A.invOmega x)
  metric : K.Bd (-0.99) (tensor g0 x - (mink 3).pull (A.ortho x))
  rate {b : ℋ Addr} : Ev (b ∈ (gate g j).slots) → K.Mag 0 (A.rate b)
  cov {b : ℋ Addr} : Ev (b ∈ (gate g j).slots) →
    K.Bd (-0.99) (((gate g j).tube ((gate g j).port b)).cov x -
      A.invOmega x • (A.ortho x).tp.mv (g.label b).cov)
  time {b : ℋ Addr} : Ev (b ∈ (gate g j).slots) →
    K.Bd (-0.99) (speed ((gate g j).tube ((gate g j).port b)) x -
      A.invOmega x ^ 2 * A.rate b)

section
variable [Cur] (c : Cell)

/-- Tube for local slot. -/
abbrev tube (b : Addr) := c.tube (c.port b)

def localIn (b : Addr) : X 3 → X 3 := toLocal (c.port b) c.vertex

def localOut (b : Addr) : X 3 → X 3 :=
  toLocal (c.port b) (c.outCut (c.port b)).vertex

/-- Nominal contribution of a virtual input: on actual rays,
before including LF phase. -/
def nominalIn (b : Addr) (u : Profile) (x : X 4) : Ten ℂ :=
  let d := tube c b
  let y := d.labels x
  sailMap d c.center (d.time x) y *ᵥ u (localIn c b y)

variable (r : Far.Row)

/-- Carrier phase sum on a row. -/
def mismatch (x : X 4) : ℝ :=
  K.val * ((∑ i, Far.sign i * (tube c (r.leaf i)).phase x) -
    (tube c r.out).phase x)

/-- LF phase sum on a row (first harmonic). -/
def shiftSum (f : LF) (x : X 4) : ℝ :=
  (∑ i,
    let d := tube c (r.leaf i)
    Far.sign i * shift d f c.lo (d.time x) (d.labels x)) +
  let d := tube c r.out
  shift d f (d.time x) c.hi (d.labels x)

def eventPoint (y : X 3) (t : ℝ) : X 4 :=
  (tube c r.out).emb (X.cons t y)

/-- Principal launch integrand. Integrate against H dt along outgoing
ray, for output normalized by H/K. Frequency factor n from quadratic derivatives
in the plane residual over transport frequency n. -/
def source (L : Addr → Label) (A : Frame)
    (n : ℤ) (f : LF) (u : Addr → Profile)
    (x : X 4) : Ten ℂ :=
  let fire := Plane.fire (r.collision L) (fun i =>
    pullSymℂ (A.ortho x).inv (nominalIn c (r.leaf i) (u (r.leaf i)) x))
  let d := tube c r.out
  let phase := n * (mismatch c r x + shiftSum c r f x)
  (I / 2 * (n : ℂ) / A.rate r.out * cis phase) •
    (sailMap d (d.time x) c.center (d.labels x) *ᵥ pullSymℂ (A.ortho x) fire)
end

/-- Propagation estimates on a cell, slot b, harmonic n, LF input f,
launching virtual trace u at cost p. -/
structure Carry (c : ℋ Cell) (b : ℋ Addr) (n : ℋ ℤ)
    (e p : ℝ) (f : ℋ LF) (u : ℋ Profile) : Prop where
  response (x : ℋ (X 4)) :
    (Cell.view c).has x → K.Bd (-a) ((tube c b).labels x) →
    K.Bd (Cell.duration c - p + 2*e - 0.98)
      (c.response f b n u x -
        cis (n * shift (tube c b) f c.lo ((tube c b).time x) ((tube c b).labels x)) •
          nominalIn c b u x)
  rapid :
    K.Rapid (e-a) (p - Cell.duration c - 0.00001) (c.pass f b n u)
  pass {y : ℋ (X 3)} : K.Bd (-a) y →
    K.Bd (Cell.duration c - p + 2*e - 0.98)
      (c.pass f b n u (localOut c b y) -
        cis (n * shift (tube c b) f c.lo c.hi y) •
          (sailMap (tube c b) c.center (c.outCut (c.port b)).ref y *ᵥ u (localIn c b y)))

/-- Description of a launch integrand along the outgoing ray of physical label y.
Continuous representative; outside the overlap width, need only the small bound. -/
structure SourceMatch (c : ℋ Cell) (r : ℋ Far.Row) (L : ℋ (Addr → Label))
    (A : ℋ Frame) (n : ℋ ℤ) (e : ℝ) (f : ℋ LF) (u : ℋ (Addr → Profile))
    (y : ℋ (X 3)) (w : ℋ (ℝ → Ten ℂ)) : Prop where
  continuous : Ev (ContinuousOn w (Set.uIcc c.lo c.hi))
  near {t : ℋ ℝ} : Ev (t ∈ Set.uIcc c.lo c.hi) →
    K.Bd (-a) (eventPoint c r y t - c.loc) →
    K.Bd (2*e - 0.98) (w t - source c r L A n f u (eventPoint c r y t))
  away {t : ℋ ℝ} : Ev (t ∈ Set.uIcc c.lo c.hi) →
    ¬ K.Bd (-a) (eventPoint c r y t - c.loc) →
    K.Bd (2*e - 0.98) (w t)

/-- Principal launch estimate at zero input cost. -/
structure Launch (g : ℋ Gate) (j : ℋ ℤ) (r : ℋ Far.Row) (A : ℋ Frame)
    (n : ℋ ℤ) (e : ℝ) (f : ℋ LF) (u : ℋ (Addr → Profile)) : Prop where
  rapid : K.Rapid (e-a) (a-1-0.00001) (rowOp f g j r n u)
  integral {y : ℋ (X 3)} : K.Bd (-a) y →
    ∃ w : ℋ (ℝ → Ten ℂ), SourceMatch (gate g j) r g.label A n e f u y w ∧
      K.Bd (2*e - 0.98)
        ((H.val / K.val) • rowOp f g j r n u (H.val • y) -
          H.val • ∫ t in (gate g j).lo..(gate g j).hi, w t)

/-! ## Basic phase regularity -/

open Cell
variable [BeamOK] {c : ℋ Cell} {x : ℋ (X 4)} {p : ℋ Port} {f : ℋ LF}

theorem speed_mag (hx : (view c).has x) (hp : Ev (c.Has p)) :
    K.Mag 0 (speed (c.tube p) x) := /-impl-/ by
  have a := view_inside hx hp
  have b := (clear hp).sound a.here
  have h : K.Mag 0 ((c.tube p).k (tensor g0) x 0) :=
    b.k.congr (by evt [a.eq] with e; rw [e])
  unfold speed
  simpa using h.div b.speed

theorem integrand_cAt (hx : (view c).has x) (hp : Ev (c.Has p)) (hf : Ev (CAt 0 f x)) :
    Ev (CAt 0 (integrand (c.tube p) f) x) := /-impl-/ by
  have a := view_inside hx hp
  have b := (clear hp).sound a.here
  have k := b.world le_rfl b.k_pull
  evt [a.eq, k.uc 0 le_top, b.back 0 le_top, b.speed_sym.uc 0 le_top,
    b.speed.lo.ne_zero, (speed_mag hx hp).lo.ne_zero, hf] with e k q s hs hz hf
  rw [e] at k q
  have sp : CAt 0 (speed (c.tube p)) x := by unfold speed; est
  unfold integrand Raw.quad Raw.bil unpack
  have hn : 2 * speed (c.tube p) x ≠ 0 := mul_ne_zero (by norm_num) hz
  est

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast
