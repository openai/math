module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Coil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsLap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# Jump estimates on short chords

These estimates serve the betweenness of taper/illumination,
the motion geometry of influences, and quantitative depth
and sign estimates at very small scales.
See ADS `dann`, coverage, propagation.

We ask for a low-level package given a single certified chord;
and for estimates directly in terms of a tuned coil's signals.
The direction is **input to observation**. We include endpoint
velocity signs; Y, x and their velocities are in pocket coordinates
pre-reversal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

/-!
## Geometry of one short-chord transmission

Numerical reasoning in dimensionless variables. A transmission
goes from an input point to a point of observation. These points lie,
up to infinitesimal errors, on a depth parabola over the meridian line.

Usually transmission follows a descending branch. But for terminal
centers on the lip there's a shift of the switch point *toward the
outside*, directing the influence inward even partway down what's
normally an outgoing branch. Shift only when the launch depth is high;
shift all the way to normalized drop 0.98 when it is particularly
high. See ADS `dann` on propagation.

We study monotonicity, quantitative gaps, and carry-over with
respect to another parabola. Also the switched transmission's
behavior near a low-depth edge.
-/

section

open ZoomCalc

variable [Zoom]

/-- Two points at normalized depths `x`, `x'` and angular offsets
`z`, `z'` from the launch center. The launch depth is `h` and
`s` is the switch offset. -/
structure Swell (κ h s x x' z z' : K) : Prop where
  bend : κ ∈ Set.Icc 0.499 0.501
  launch : h ∈ Set.Icc 5e-7 3
  par : LapEq 1 (x + κ*z^2) h
  par' : LapEq 1 (x' + κ*z'^2) h
  secant : LapEq (z' - z) (x - x') (κ * (z'^2 - z^2))
  swing : Lap 1 (κ*s^2) 0.98
  centered : h ≤ 0.99 → s = 0
  branch : (Lap 1 s z ∧ z ≤ z') ∨ (Lap 1 z s ∧ z' ≤ z)

namespace Swell
open scoped Shore

variable {κ h s x x' z z' : K} (w : Swell κ h s x x' z z')
include w

theorem flip : Swell κ h (-s) x x' (-z) (-z') where
  bend := w.bend
  launch := w.launch
  par := by kshore [w.par]
  par' := by kshore [w.par']
  secant := by kshore [w.secant]
  swing := by kshore [w.swing]
  centered g := by kshore [w.centered g]
  branch := w.branch.symm.imp
    (fun a => ⟨a.1.neg, neg_le_neg a.2⟩)
    (fun a => ⟨a.1.neg, neg_le_neg a.2⟩)

theorem switch : |s| ≤ 1.41 := by
  kshore [w.bend.1 * sq_nonneg s, w.swing, sq_nonneg (s + 1.4), sq_nonneg (s - 1.4)]

/-! ### Descending branch or shifted transmission -/

private theorem smallSlopeHigh {u r : K}
    (a : u ∈ Set.Icc (s - 1e-6) (0.000251 - s))
    (b : LapEq 1 (r + κ*u^2) h) (g : 0.99 < h) : 0.009 < r := by
  have v : u^2 - s^2 ≤ 0.001 := by kshore [a.1 * a.2, abs_le.mp w.switch]
  have k : 0 ≤ κ := by kshore [w.bend.1]
  kshore [k * v, w.bend.2, b, g, w.swing]

private theorem smallSlopeLow {u r : K}
    (a : u ∈ Set.Icc (s - 1e-6) (0.000251 - s))
    (b : LapEq 1 (r + κ*u^2) h) (mid : s = 0) : h - 3e-7 < r := by
  have ax : u ∈ Set.Icc (-0.0003) 0.0003 := by kshore [a, mid]
  have v : u^2 ≤ 1e-7 := by kshore [ax.1 * ax.2]
  have k : 0 ≤ κ := by kshore [w.bend.1]
  kshore [k * v, w.bend.2, b, w.launch.1]

private theorem normalRight (sw : Lap 1 0 z) (m : z ≤ z')
    (bound : z + z' ≤ 1) : Lap 1 x' x := by
  have slope : Lap 1 0 (z + z') := by kshore [sw, m]
  have k : 0 ≤ κ := by kshore [w.bend.1]
  have pos : Lap 1 0 (κ * (z + z')) := by kshore [slope * k, w.bend.2]
  kshore [w.par, w.par', pos * m, sw, bound]

private theorem strongRight (m : z ≤ z') (g : 0.00025 ≤ z + z') :
    x' ≤ x - 1e-4 * |z' - z| := by
  have v : 0.00012 ≤ κ * (z + z') := by kshore [g * w.bend.1]
  rw [abs_of_nonneg (sub_nonneg.mpr m)]
  kshore [w.secant, v * m]

private theorem classifyRight (sw : Lap 1 s z) (m : z ≤ z') :
    x' ≤ x - 1e-4 * |z' - z| ∨
      Lap 1 x' x ∧ h - 3e-7 < x ∧ h - 3e-7 < x' ∨
      s ≠ 0 ∧ 0.009 < x ∧ 0.009 < x' := by
  rcases le_total 0.00025 (z + z') with g | g
  · exact .inl (w.strongRight m g)
  have a : z ∈ Set.Icc (s - 1e-6) (0.000251 - s) := by kshore [sw, m, g]
  have b : z' ∈ Set.Icc (s - 1e-6) (0.000251 - s) := by kshore [sw, m, g]
  right
  by_cases e : s = 0
  · exact .inl ⟨w.normalRight (e ▸ sw) m (by kshore [g]),
      w.smallSlopeLow a w.par e, w.smallSlopeLow b w.par' e⟩
  · have t : 0.99 < h := lt_of_not_ge (fun d => e (w.centered d))
    exact .inr ⟨e, w.smallSlopeHigh a w.par t, w.smallSlopeHigh b w.par' t⟩

private theorem classify :
    x' ≤ x - 1e-4 * |z' - z| ∨
      Lap 1 x' x ∧ h - 3e-7 < x ∧ h - 3e-7 < x' ∨
      s ≠ 0 ∧ 0.009 < x ∧ 0.009 < x' := by
  rcases w.branch with ⟨sw,m⟩ | ⟨sw,m⟩
  · exact w.classifyRight sw m
  · simpa only [← neg_sub', abs_neg, ne_eq, neg_eq_zero] using
      (w.flip.classifyRight sw.neg (neg_le_neg m))

/-- Except for shifted transmissions at appreciable depth,
movement to the observer is toward smaller depths. -/
theorem descends (g : s = 0 ∨ x ≤ 0.009 ∨ x' ≤ 0.009) :
    Lap 1 x' x := by
  rcases w.classify with a | b | c
  · kshore [a]
  · exact b.1
  · exfalso
    rcases g with e | l | l
    · exact c.1 e
    · exact c.2.1.not_ge l
    · exact c.2.2.not_ge l

/-- Exact estimate even for tiny movements, when one point
is at very low depth. -/
theorem gap {c : K} (hi : c ≤ 0.009) (lo : c ≤ h - 3e-7)
    (g : x ≤ c ∨ x' ≤ c) :
    x' ≤ x - 1e-4 * |z' - z| := by
  rcases w.classify with a | b | c
  · exact a
  · exfalso; kshore [b.2, g, lo]
  · exfalso; kshore [c.2, g, hi]

private theorem endpoint {r u c : K} (hi : c ≤ 0.009) (lo : c ≤ h - 3e-7) (a : Lap 1 s u)
    (b : LapEq 1 (r + κ*u^2) h) (g : r ≤ c) : 7e-4 < u := by
  have k : 0 ≤ κ := by kshore [w.bend.1]
  have pos : 0 ≤ u := by
    apply le_of_not_gt
    intro q
    have i : u ∈ Set.Icc (s - 1e-6) (0.000251 - s) := by kshore [q, a]
    rcases le_or_gt h 0.99 with t | t
    · exact (w.smallSlopeLow i b (w.centered t)).not_ge (g.trans lo)
    · kshore [w.smallSlopeHigh i b t, g, hi]
  apply lt_of_not_ge
  intro e
  have v : u^2 ≤ 5e-7 := by kshore [pos * e]
  kshore [k * v, w.bend.2, g, b, lo]

theorem endpoint_start {c : K} (hi : c ≤ 0.009) (lo : c ≤ h - 3e-7)
    (sw : Lap 1 s z) (g : x ≤ c) : 7e-4 < z :=
  w.endpoint hi lo sw w.par g

theorem endpoint_stop {c : K} (hi : c ≤ 0.009) (lo : c ≤ h - 3e-7)
    (sw : Lap 1 s z') (g : x' ≤ c) : 7e-4 < z' :=
  w.endpoint hi lo sw w.par' g

/-! ### Carry a scallop -/

private theorem carryRight (sw : Lap 1 s z) (m : z ≤ z')
    {r t : K} (near : |r| ≤ 10) (side : Lap 1 (s*r) 0)
    (a : Lap 1 (x + κ*(z-r)^2) t) :
    Lap 1 (x' + κ*z'^2) t ∨ Lap 1 (x' + κ*(z'-r)^2) t := by
  have k : 0 ≤ κ := by kshore [w.bend.1]
  rcases le_total 0 r with p | p
  · right; kshore [m * p * k, w.par, w.par', a]
  · have q : Lap 1 (z*r) 0 := by kshore [sw * p, side, abs_le.mp near]
    left; kshore [q * k, w.bend.2, k * sq_nonneg r, w.par, w.par', a]

/-- A point acquired by a neighboring center, offset `r`
(same row), transmits into reach by that center or the mover's.
We need the neighbor not to be in the direction of a switch shift;
this will be automatic because only terminal centers shift. -/
theorem carry {r t : K} (near : |r| ≤ 10) (side : Lap 1 (s*r) 0)
    (a : Lap 1 (x + κ*(z-r)^2) t) :
    Lap 1 (x' + κ*z'^2) t ∨ Lap 1 (x' + κ*(z'-r)^2) t := by
  rcases w.branch with ⟨sw,m⟩ | ⟨sw,m⟩
  · exact w.carryRight sw m near side a
  · kshore [w.flip.carryRight sw.neg (neg_le_neg m)
      (r := -r) (t := t) (abs_neg r ▸ near) (by kshore [side]) (by kshore [a])]

/-! ### Edge effect of a full shift -/

/-- For the switch shifted all the way to the right,
transmission across the edge implies negative final offset.
(Mirror this for left terminals.) -/
theorem edge {θ : K} (hi : h ≤ 1.001)
    (full : Lap 1 0.98 (κ*s^2)) (right : 0 ≤ s)
    (high : 0.04 ≤ θ) (start : Lap 1 θ x) (stop : ¬ Lap 1 θ x') :
    z' < 0 := by
  apply lt_of_not_ge
  intro p
  have k : 0 ≤ κ := by kshore [w.bend.1]
  rcases w.branch with ⟨sw,_⟩ | ⟨_,m⟩
  · have sq : Lap 1 (s^2) (z^2) := by
      kshore [sw * right, abs_le.mp w.switch, sq_nonneg (z - s)]
    kshore [sq * k, w.bend.2, full, start, w.par, hi, high]
  · have q : z'^2 ≤ z^2 := by kshore [m * p, sq_nonneg (z - z')]
    kshore [q * k, w.par, w.par', start, stop]

end Swell

end

open ZoomCalc

open Ultra T.Glide DSL Set
open Signals

variable [Zoom]

namespace Signals

/-- Normalized threshold where we ask for quantitative descending
estimates: D actuations 2e-7, G chords 2e-5. -/
def cut (roof : Bool) : K := 0.2 * C roof

/-- Directions relative to a switch. -/
def right (p : Pattern) (σ s t : K) : Prop :=
  σ - 2 * half p ≤ s ∧ s ≤ t

def left (p : Pattern) (σ s t : K) : Prop :=
  s ≤ σ + 2 * half p ∧ t ≤ s

def sends (p : Pattern) (σ s t : K) : Prop :=
  right p σ s t ∨ left p σ s t

/-- Parameters between observation t and the switch region. -/
def behind (p : Pattern) (σ t : K) : Set K :=
  Icc (min t (σ - 2 * half p)) (max t (σ + 2 * half p))

/-- Approximate switch offset, in the normalized Y coordinate. -/
def swing (p : Pattern) (r : Thread K) (y h : K) : K :=
  r.ribbon.side y * K.sqrt (0.98 / bend p.b y) * rise 0.990 0.995 h

end Signals

/-! ## One chord -/

namespace Chord

def x (q : Chord K) (a : Coord K) : K := q.pos a 2

variable (q : Chord K) (p : Pattern) (y : K)

/-- Normalized quantities. -/
def H (l : Launch K) : K := q.crest y l / p.diam

def X (a : Coord K) : K := q.x a / p.diam

def z (a : Coord K) : K := (q.Y a - y) / p.ℓ

variable (r : Thread K)

/-- Switch parameter for the chosen sector. -/
def σ (l : Launch K) : K := switch p r y (q.H p y l)

/-- At an illuminating launch height (slightly enlarged above).
The geometry of direction of transmission, under the switch rule. -/
structure Bridge (l : Launch K) : Prop where
  middle {s} : |s - q.σ p y r l| ≤ 2 * half p →
    p.wavy y (l,s) ∧ cut r.roof * p.diam ≤ q.x (l,s)
  behind {s t} : p.wavy y (l,t) → s ∈ Signals.behind p (q.σ p y r l) t →
    p.wavy y (l,s) ∧ min (cut r.roof * p.diam) (q.x (l,t)) ≤ q.x (l,s)
  swell {s t} : p.wavy y (l,s) → p.wavy y (l,t) →
    sends p (q.σ p y r l) s t →
    Swell (bend p.b y) (q.H p y l) (swing p r y (q.H p y l))
      (q.X p (l,s)) (q.X p (l,t)) (q.z p y (l,s)) (q.z p y (l,t))
  right {s} : p.wavy y (l,s) → q.σ p y r l - 2 * half p ≤ s →
    q.x (l,s) ≤ cut r.roof * p.diam → q.vel (l,s) 2 ≤ -1e-4 * p.ℓ
  left {s} : p.wavy y (l,s) → s ≤ q.σ p y r l + 2 * half p →
    q.x (l,s) ≤ cut r.roof * p.diam → 1e-4 * p.ℓ ≤ q.vel (l,s) 2

/-- Normalized parabolic estimates on the short window, even
without signal-range hypotheses on launch. -/
structure Rise : Prop where
  bend : Geo.bend p.b y ∈ Icc 0.499 0.501
  speed : p.start y r.k 3 ∈ Icc 0.99 1.01
  half_pos : 0 < half p
  switch_size (h) : |switch p r y h| ≤ 1.5 * p.ℓ
  slope {a b} : p.wavy y a → p.wavy y b → a.1 = b.1 → a.2 ≤ b.2 →
    q.Y b - q.Y a ∈ Icc (0.97 * (b.2 - a.2)) (1.03 * (b.2 - a.2))
  secant {a b} : p.wavy y a → p.wavy y b → a.1 = b.1 →
    ∃ e f, Price p.buffer e ∧ Price p.buffer f ∧
      q.z p y b - q.z p y a = (p.start y r.k 3 + e) * ((b.2 - a.2) / p.ℓ) ∧
      q.X p b - q.X p a =
        (- Geo.bend p.b y * (q.z p y a + q.z p y b) + f) * (q.z p y b - q.z p y a)
  angle {a} : p.wavy y a →
    LapEq 1 (q.z p y a) (p.start y r.k 3 * (a.2 / p.ℓ))
  parabola {a} : p.wavy y a →
    LapEq 1 (q.X p a + Geo.bend p.b y * q.z p y a ^ 2) (q.H p y a.1)
  velocity {a} : p.wavy y a → q.vel a 3 ∈ Icc 0.97 1.03 ∧
    LapEq 1 (q.vel a 2 / p.ℓ) (-2 * Geo.bend p.b y * q.z p y a * q.vel a 3)
  size {a} : p.wavy y a → q.H p y a.1 ≤ 3 → -0.25 * p.diam ≤ q.x a →
    |q.Y a - y| ≤ 3 * p.ℓ ∧ |a.2| ≤ 3 * p.ℓ ∧ |q.vel a 2| ≤ 4 * p.ℓ
  bridge {l} : p.pure y l → q.H p y l ∈ Icc (0.5 * C r.roof) 3 → q.Bridge p y r l

end Chord

/-! ## Coil -/

namespace Coil

variable (c : Coil)

def Y (a : Coord K) : K := c.spindle.play a 3
def vel (a : Coord K) : Vec K := (c.chord (c.spindle.center a.1)).vel a
def relX (a : Coord K) : K := c.depth a / c.diam
def relY (a : Coord K) : K := (c.Y a - c.spindle.center a.1) / c.ℓ
def floor : K := cut c.roof * c.diam

/-- At a lit point. -/
structure Glint (a : Coord K) : Prop where
  center : c.Center (c.spindle.center a.1)
  wavy : c.wavy (c.spindle.center a.1) a
  depth : c.taper.lo ≤ c.depth a
  band : c.pocket a ∈ c.b.pocketBand
  level : c.b.level (c.wing.chart.pos a) = c.depth a
  launch : c.crest a.1 ∈ Icc (0.5 * C c.roof) (Signals.M c.roof + 2 * fuzz)
  angle : |c.Y a - c.spindle.center a.1| ≤ 3 * c.ℓ
  size : |a.2| ≤ 3 * c.ℓ
  parabola : LapEq 1 (c.relX a + bend c.b (c.spindle.center a.1) * c.relY a ^ 2) (c.crest a.1)
  vel_y : c.vel a 3 ∈ Icc 0.97 1.03
  vel_x : |c.vel a 2| ≤ 4 * c.ℓ
  right : c.switch a.1 - 2 * half c.toPattern ≤ a.2 →
    c.depth a ≤ c.floor → c.vel a 2 ≤ -1e-4 * c.ℓ
  left : a.2 ≤ c.switch a.1 + 2 * half c.toPattern →
    c.depth a ≤ c.floor → 1e-4 * c.ℓ ≤ c.vel a 2

/-- Law package on one coil. -/
structure Rising : Prop where
  half_pos : 0 < half c.toPattern
  glint {a} : 0 < c.wing.chart.light a → c.Glint a
  minus {a} : c.Pure a.1 → 0 < c.wing.warp.minus (c.wing.warp.bend a) →
    c.switch a.1 - 2 * half c.toPattern ≤ a.2
  plus {a} : c.Pure a.1 → 0 < c.wing.warp.plus (c.wing.warp.bend a) →
    a.2 ≤ c.switch a.1 + 2 * half c.toPattern
  hinge_left {a} : c.Pure a.1 → a.2 ≤ c.switch a.1 - half c.toPattern → c.wing.hinge a = 0
  hinge_right {a} : c.Pure a.1 → c.switch a.1 + half c.toPattern ≤ a.2 → c.wing.hinge a = 1
  middle {a} : 0 < c.wing.shine a.1 → |a.2 - c.switch a.1| ≤ 2 * half c.toPattern →
    c.wing.canvas a = 1 ∧ c.floor ≤ c.depth a
  full {a} : 0 < c.wing.shine a.1 → c.Wavy a → c.taper.hi ≤ c.depth a →
    c.wing.canvas a = 1
  behind {l s t} : 0 < c.wing.canvas (l,t) → s ∈ behind c.toPattern (c.switch l) t →
    c.wing.canvas (l,t) ≤ c.wing.canvas (l,s) ∧
    min c.floor (c.depth (l,t)) ≤ c.depth (l,s)
  slope {a b} : 0 < c.wing.chart.light a → 0 < c.wing.chart.light b → a.1 = b.1 → a.2 ≤ b.2 →
    c.Y b - c.Y a ∈ Icc (0.97 * (b.2 - a.2)) (1.03 * (b.2 - a.2))
  upper {a b} : 0 < c.wing.chart.light a → 0 < c.wing.chart.light b → a.1 = b.1 →
    |c.depth b - c.depth a| ≤ 4 * c.ℓ * |c.Y b - c.Y a|
  gap {a b} : 0 < c.wing.chart.light a → 0 < c.wing.chart.light b → a.1 = b.1 →
    sends c.toPattern (c.switch a.1) a.2 b.2 → (c.depth a ≤ c.floor ∨ c.depth b ≤ c.floor) →
    c.depth b ≤ c.depth a - 1e-4 * c.ℓ * |c.Y b - c.Y a|
  swell {a b} : 0 < c.wing.chart.light a → 0 < c.wing.chart.light b → a.1 = b.1 →
    sends c.toPattern (c.switch a.1) a.2 b.2 →
    Swell (bend c.b (c.spindle.center a.1)) (c.crest a.1)
      (swing c.toPattern c.toThread (c.spindle.center a.1) (c.crest a.1))
      (c.relX a) (c.relX b) (c.relY a) (c.relY b)

end Coil

class Jump : Prop where
  chord [Zoom] {p : Pattern} {q : Chord K} {y : K} (r : Thread K) :
    p.Valid → r.k ∈ Icc 0 5 → p.b.Pocket (y / p.b.a) → q.Safe p y r.k → q.Rise p y r
  coil [Zoom] {c : Coil} : c.Tuned → c.Rising

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
