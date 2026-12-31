module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.PlaneCoordinatesAndAreaCalculus
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot

/-!
# Geometry of the reference meridian

Paper II A3–A6. Parameter pair `(t,x)` is physical (slot) time and material
short-loop label, the latter of period **one**. Position `Y (t,x)` uses
(radius, height), denoted `(r,z)`, before the film's own displacement.

* `MovingLoop` gives us metric density and arclength.
* `Wind`: transversal direction, imposed velocity and potential.
* With `Room` we have unit-rate geometry in arclength and slot time,
  relative bounds for metric and radius, and outward expansion in both
  programs. In the disk, the tangent is Lipschitz up to orientation
  (obtained via torus foliation). In the neck we have single-pass geometry.
  There are pauses at both ends (extending to all times) and around the join.
  In particular the whole meridian stays still for the quiet analysis.
  Label zero specifies the marked center of the final profile, with exact
  radius `Slot.rStar`.
* **Off the loop**: transverse chart and the geometric coefficients of A4.4
  and A4.6. See `Symbols` for the cancellations and symbol bounds.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set

variable [Scale]

/-! ## Meridian length units -/

/-- Reference meridian and length metric. This light interface contains enough
for arclength theory; see `Arc`. For the full geometry of the two programs,
including the metric identity and expansion, see `Room`. -/
class MovingLoop where
  /-- Reference meridian in physical coordinates (radius, height). -/
  Y : 𝓡 × 𝓡 → 𝓡 × 𝓡
  /-- Metric density (length of `∂x Y`) relative to the fixed short-loop label. -/
  g : 𝓡 × 𝓡 → 𝓡
  regular_Y : Regular Y
  regular_g : Regular g
  period_Y : Function.Periodic Y (0, 1)
  period_g : Function.Periodic g (0, 1)
  g_pos (p) : 0 < g p
  one_le_g (p) : 1 ≤ ‖g p‖
  jet_g (p) : JetBound {d : 𝓡 × 𝓡 | ‖d.1‖ ≤ 1 ∧ ‖d.2‖ ≤ ‖g p‖⁻¹} g p ‖g p‖

namespace MovingLoop

section

variable [MovingLoop]

/-- Radius. -/
def r (p : 𝓡 × 𝓡) : 𝓡 := (Y p).1

/-- Unit tangent. -/
def tangent (p : 𝓡 × 𝓡) : 𝓡 × 𝓡 := (g p)⁻¹ • dirDerivWithin univ (0, 1) Y p

/-- Cheap differentiations in label coordinates. -/
def cap (p : 𝓡 × 𝓡) : Set (𝓡 × 𝓡) := {d | ‖d.1‖ ≤ 1 ∧ ‖d.2‖ ≤ ‖g p‖⁻¹}

/-- Relative length change per unit time. -/
def m (p : 𝓡 × 𝓡) : 𝓡 := dirDerivWithin univ (1, 0) g p / g p

/-- Arclength parameter starting at the marked center. -/
def arc (p : 𝓡 × 𝓡) : 𝓡 := intervalIntegral 0 p.2 fun x => g (p.1, x)

/-- Total length. -/
def len (t : 𝓡) : 𝓡 := arc (t, 1)

/-- Relative rate of change of total length. -/
def mu (t : 𝓡) : 𝓡 := dirDerivWithin univ 1 len t / len t

/-- Primitive of the strain-rate discrepancy. -/
def accel (p : 𝓡 × 𝓡) : 𝓡 := intervalIntegral 0 p.2 fun x => g (p.1, x) * (m (p.1, x) - mu p.1)

/-- Cheap spatial differentiations. -/
def xcap (p : 𝓡 × 𝓡) : Set 𝓡 := {d | ‖d‖ ≤ ‖g p‖⁻¹}

/-- Inverse of `arc` at fixed time. -/
def label (p : 𝓡 × 𝓡) : 𝓡 :=
  Function.invFun (fun x => arc (p.1, x)) p.2

/-- Profile in arclength coordinates. -/
def byArc (t s : 𝓡) : 𝓡 × 𝓡 := Y (t, label (t, s))

theorem g_norm_pos (p) : 0 < ‖g p‖ := zero_lt_one.trans_le (one_le_g p)

theorem deriv_Y (p) : dirDerivWithin univ (0, 1) Y p = g p • tangent p := by
  rw [tangent, smul_inv_smul₀ (g_pos _).ne']

end

/-! ## Geometry at the reference loop -/

open Meridian

/-- Additional data accompanying the reference motion. -/
class Wind where
  /-- Transversal direction (`Y+h*nu` is the physical position). -/
  nu : 𝓡 × 𝓡 → 𝓡 × 𝓡
  /-- Imposed velocity (radius, height). -/
  u : 𝓡 × (𝓡 × 𝓡) → 𝓡 × 𝓡
  /-- Potential in physical space. -/
  potential : 𝓡 × AsymptoticVector3 → 𝓡

export Wind (nu u potential)

/-- Place a meridian point/vector at (radian) angle `θ`. -/
def rev (θ : 𝓡) (v : 𝓡 × 𝓡) : AsymptoticVector3 := ![v.1 * ccos θ, v.1 * csin θ, v.2]

/-- Either program on its own, early to late in the *outward* direction. Like
`ChargingGeometry.Outward` but without restricting to the scheduling horizon. -/
def Outward (s t : 𝓡) : Prop :=
  (t ≤ s ∧ s ≤ ChargingGeometry.join) ∨ (ChargingGeometry.join ≤ s ∧ s ≤ t)

/-- Two times in a common pause. -/
def Paused (t t' : 𝓡) : Prop :=
  (t < ChargingGeometry.entry + ChargingGeometry.budget ∧
    t' < ChargingGeometry.entry + ChargingGeometry.budget) ∨
  (|t - ChargingGeometry.join| < 1 / 100 ∧ |t' - ChargingGeometry.join| < 1 / 100) ∨
  (ChargingGeometry.calm - ChargingGeometry.budget < t ∧
    ChargingGeometry.calm - ChargingGeometry.budget < t')

theorem Paused.symm {t s} (h : Paused t s) : Paused s t := by
  rcases h with h | h | h
  · exact .inl h.symm
  · exact .inr (.inl h.symm)
  · exact .inr (.inr h.symm)

section Geometry

variable [MovingLoop] [Wind]

structure RestAt (t t₀ : 𝓡) : Prop where
  Y (x) : Y (t, x) = Y (t₀, x)
  g (x) : g (t, x) = g (t₀, x)
  nu (x) : nu (t, x) = nu (t₀, x)
  potential (z) : potential (t, z) = 0
  u (v) : u (t, v) = 0

private theorem tie {t s a} (l : RestAt t a) (h : RestAt s a) : RestAt t s :=
  ⟨fun x => (l.Y x).trans (h.Y x).symm,
    fun x => (l.g x).trans (h.g x).symm,
    fun x => (l.nu x).trans (h.nu x).symm, l.potential, l.u⟩

variable [Params]

/-- Main loop estimates at unit slot scales. For the finer time scales of
the geodesic argument see `ChargingGeometry.Timed`. -/
class Room : Prop where
  -- Reference meridian
  r_pos (p) : 0 < r p
  r_lower (p) : ‖Slot.rStar‖ ≤ ‖r p‖
  r_upper (p) : ‖r p‖ ≤ 1
  tangent_unit (p) : Meridian.dot (tangent p) (tangent p) = 1
  small_Y (p) : cmag (Y p) ≤ 1000
  jet_Y (p) : JetBound (cap p) Y p 1
  jet_r (p) : JetBound (cap p) r p ‖r p‖
  expand {s t} (h : Outward s t) (x) : ‖g (s, x)‖ ≤ ‖g (t, x)‖
  g_upper (p) : ‖g p‖ ≤ scalePowerNorm 2.1

  -- Disk
  r_disk {p} (h : p.1 ≤ ChargingGeometry.join) : ‖r p‖ = 1
  g_disk {p} (h : p.1 ≤ ChargingGeometry.join) : ‖g p‖ ≤ scalePowerNorm 1.2
  len_entry : ‖len ChargingGeometry.entry‖ = scalePowerNorm 1.1
  tangent_disk {t} (h : t ≤ ChargingGeometry.join) (x x') :
    ‖tangent (t, x) - tangent (t, x')‖ ≤ ‖Y (t, x) - Y (t, x')‖ ∨
    ‖tangent (t, x) + tangent (t, x')‖ ≤ ‖Y (t, x) - Y (t, x')‖

  -- Neck includes join
  center : Y (ChargingGeometry.calm, 0) = (Slot.rStar, 0)
  len_neck {t} (h : ChargingGeometry.join ≤ t) : ‖len t‖ = 1
  neck_product {p} (h : ChargingGeometry.join ≤ p.1) : ‖g p‖ * ‖r p‖ ^ 2 = 1
  upward {p} (h : ‖r p‖ < 1) : 0 < (tangent p).2
  neck_iso {t x x'} (h : ChargingGeometry.join ≤ t) (d : ‖Y (t, x) - Y (t, x')‖ < 1) :
    ∃ k ∈ cInt, ‖x - x' - k‖ < ‖g (t, x)‖⁻¹

  -- Pauses (including open neighborhoods of all three times)
  pause_entry {t} (h : t < ChargingGeometry.entry + ChargingGeometry.budget) :
    RestAt t ChargingGeometry.entry
  pause_join {t} (h : |t - ChargingGeometry.join| < 1 / 100) : RestAt t ChargingGeometry.join
  pause_calm {t} (h : ChargingGeometry.calm - ChargingGeometry.budget < t) :
    RestAt t ChargingGeometry.calm

  -- Wind
  move_Y (p) : dirDerivWithin univ (1, 0) Y p = u (p.1, Y p)
  regular_u : Regular u
  regular_potential : Regular potential
  jet_u (t) {v} (h : ‖v‖ ≤ 1) : JetBound {d | ‖d‖ ≤ 1} u (t, v) 1
  jet_potential (t) {z} (h : ‖z‖ ≤ 1) :
    JetBound {d | ‖d‖ ≤ 1} potential (t, z) 1
  grad_potential (t θ v) :
    cgrad univ (fun z => potential (t, z)) (rev θ v) = rev θ (u (t, v))
  lap_potential (t z) : clap univ (fun y => potential (t, y)) z = 0

  div_u (t v) :
    (u (t, v)).1 + v.1 * ((dirDerivWithin univ (0, (1, 0)) u (t, v)).1 +
      (dirDerivWithin univ (0, (0, 1)) u (t, v)).2) = 0

  -- Transversal direction
  regular_nu : Regular nu
  period_nu : Function.Periodic nu (0, 1)
  jet_nu (p) : JetBound (cap p) nu p 1
  det_nu (p) : 1 / 2 ≤ wedge (nu p) (tangent p)
  nu_disk {p} (h : p.1 ≤ ChargingGeometry.join) : nu p = ((tangent p).2, -(tangent p).1)
  nu_narrow {p} (h : ‖r p‖ < 1) : nu p = (1, 0)

namespace Room

variable [Room]

theorem g_join (x) : ‖g (ChargingGeometry.join, x)‖ = 1 := by
  have h := neck_product (p := (ChargingGeometry.join, x)) le_rfl
  rwa [r_disk le_rfl, one_pow, mul_one] at h

theorem expand_area {s t} (h : Outward s t) (x) :
    ‖g (s, x)‖ * ‖r (s, x)‖ ^ 2 ≤ ‖g (t, x)‖ * ‖r (t, x)‖ ^ 2 := by
  have k := expand h x
  rcases h with ⟨a, b⟩ | ⟨b, a⟩
  · rw [r_disk (p := (s, x)) b, r_disk (p := (t, x)) (a.trans b), one_pow, mul_one, mul_one]
    exact k
  · rw [neck_product (p := (s, x)) b, neck_product (p := (t, x)) (b.trans a)]

end Room

theorem Paused.rest [Room] {t s} (h : Paused t s) : RestAt t s := by
  rcases h with h | h | h
  · exact tie (Room.pause_entry h.1) (Room.pause_entry h.2)
  · exact tie (Room.pause_join h.1) (Room.pause_join h.2)
  · exact tie (Room.pause_calm h.1) (Room.pause_calm h.2)

theorem r_norm_pos [Room] (p) : 0 < ‖r p‖ := norm_pos_iff.mpr (Room.r_pos p).ne'

/-- Passage weight: inverse metric on the disk, one in the neck. -/
def weight (p : 𝓡 × 𝓡) : ℝ :=
  if p.1 ≤ ChargingGeometry.join then ‖g p‖⁻¹ else 1

theorem weight_eq [Room] (p) : weight p = (‖g p‖ * ‖r p‖ ^ 2)⁻¹ := by
  unfold weight
  split
  next h => rw [Room.r_disk h, one_pow, mul_one]
  next h => rw [Room.neck_product (p := p) (le_of_not_ge h), inv_one]

end Geometry

section

variable [MovingLoop]

theorem weight_pos (p) : 0 < weight p := by
  unfold weight
  split
  · exact inv_pos.mpr (g_norm_pos p)
  · exact one_pos

theorem weight_le (p) : weight p ≤ 1 := by
  unfold weight
  split
  · exact inv_le_one_of_one_le₀ (one_le_g p)
  · exact le_rfl

theorem neck_weight [Params] [Wind] [Room] {p : 𝓡 × 𝓡} (hp : ChargingGeometry.join ≤ p.1) :
    weight p = 1 := by
  rw [weight_eq, Room.neck_product hp, inv_one]

end

/-! ## Meridian transversal coordinates

Paper II A4.1 and A4.4. The assigned transversal direction `nu` is radial
near the axis, and normal in the disk motion. We also keep here the imposed
velocity and its potential, describing how the reference geometry moves.

We distinguish three vertical coordinates:

* `h`: physical offset along `nu`;
* `y`: signed area offset per unit arclength;
* normalized `a = y / r²`, with companion `b = ∂ₛy / r²`.

Local inverse functions are used only for arguments *small* in natural units
(`r` for physical offsets, `r²` for area).
-/

variable [MovingLoop] [Wind]

/-- Meridian chart by physical height. -/
def chart (w : (𝓡 × 𝓡) × 𝓡) : 𝓡 × 𝓡 :=
  Y w.1 + w.2 • nu w.1

/-- Meridian area offset at given height. Integrate
`(r+h*nu_r) * det(nu,tangent+h∂ₛnu)` in `h`. -/
def areaY (w : (𝓡 × 𝓡) × 𝓡) : 𝓡 :=
  let p := w.1
  let h := w.2
  let d := wedge (nu p) (tangent p)
  let k := wedge (nu p) (dirDerivWithin univ (0, 1) nu p) / g p
  r p * d * h + (r p * k + (nu p).1 * d) * h ^ 2 / 2 + (nu p).1 * k * h ^ 3 / 3

/-- Inverse of `areaY`, used only within the open ball `areaTube`. -/
def height (w : (𝓡 × 𝓡) × 𝓡) : 𝓡 :=
  Classical.epsilon fun h => ‖h‖ < ‖r w.1‖ ∧ areaY (w.1, h) = w.2

def heightTube : Set ((𝓡 × 𝓡) × 𝓡) := {w | ‖w.2‖ < ‖r w.1‖}

def areaTube : Set ((𝓡 × 𝓡) × 𝓡) := {w | ‖w.2‖ < ‖r w.1‖ ^ 2}

/-- Position as function of area offset. -/
def chartY (w : (𝓡 × 𝓡) × 𝓡) : 𝓡 × 𝓡 :=
  chart (w.1, height w)

/-- Derivative along area transversal. -/
def vert (w : (𝓡 × 𝓡) × 𝓡) : 𝓡 × 𝓡 :=
  dirDerivWithin univ (0, 1) chartY w

/-- Imposed tangential coordinate velocity (arclength units). -/
def vstar (w : (𝓡 × 𝓡) × 𝓡) : 𝓡 :=
  (chartY w).1 * wedge (vert w) (u (w.1.1, chartY w) - dirDerivWithin univ ((1, 0), 0) chartY w)

/-- Its primitive from zero. -/
def vprim (w : (𝓡 × 𝓡) × 𝓡) : 𝓡 := intervalIntegral 0 w.2 fun y => vstar (w.1, y)

/-! ### Normalized coefficients

Our hats are functions of `((t,x),(a,b))` with
`a = y/r²`, `b = ∂ₛy/r²` (the latter ignored in several of them).
They are bounded together with all derivatives in natural units.
-/

abbrev Off := (𝓡 × 𝓡) × (𝓡 × 𝓡)

def offTube : Set Off := {q | ‖q.2‖ < 1}

def offCap (p : 𝓡 × 𝓡) : Set Off := cap p ×ˢ {ab | ‖ab‖ ≤ 1}

/-- Area argument. -/
def offY (q : Off) : (𝓡 × 𝓡) × 𝓡 :=
  (q.1, r q.1 ^ 2 * q.2.1)

/-- `R/r`. -/
def rHat (q : Off) : 𝓡 := (chartY (offY q)).1 / r q.1

/-- `h/r`. -/
def hHat (q : Off) : 𝓡 := height (offY q) / r q.1

/-- `v*/r²`. -/
def vHat (q : Off) : 𝓡 := vstar (offY q) / r q.1 ^ 2

/-- `vprim/r⁴`. -/
def vpHat (q : Off) : 𝓡 := vprim (offY q) / r q.1 ^ 4

/-- Tangent vector of graph (`L` in A4). -/
def lHat (q : Off) : 𝓡 × 𝓡 :=
  (g q.1)⁻¹ • dirDerivWithin univ ((0, 1), 0) chartY (offY q) +
  (r q.1 ^ 2 * q.2.2) • vert (offY q)

/-- `(A-1)/r²`. -/
def aHat (q : Off) : 𝓡 :=
  ((Meridian.dot (lHat q) (lHat q))⁻¹ - 1) / r q.1 ^ 2

/-- `M`. -/
def mHat (q : Off) : 𝓡 := Meridian.dot (lHat q) (vert (offY q))

/-- `r²N`. -/
def nHat (q : Off) : 𝓡 :=
  r q.1 ^ 2 * Meridian.dot (vert (offY q)) (vert (offY q))

/-- Pullback of the imposed potential. -/
def phiHat (q : Off) : 𝓡 := potential (q.1.1, rev 0 (chartY (offY q)))

/-- Perturbation of the length factor, divided by reference radius squared. -/
def tHat (q : Off) : 𝓡 :=
  (csqrt (Meridian.dot (lHat q) (lHat q)) - 1) / r q.1 ^ 2

/-- Vertical vector in radius units. -/
def vectHat (q : Off) : 𝓡 × 𝓡 := r q.1 • vert (offY q)

/-- An order-zero geometric coefficient in natural units. -/
structure Symbol (f : Off → 𝓡) : Prop where
  reg : RegularOn f offTube
  periodic : Function.Periodic f ((0, 1), 0)
  pause {t t'} (h : Paused t t') (x ab) : f ((t, x), ab) = f ((t', x), ab)
  jet {q} (hq : q ∈ offTube) : JetBound (offCap q.1) f q 1

end MovingLoop
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
