module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFBrackets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeBasis

/-!
# Stripping a carrier

Envelope calculus for junction bands (ADS jbelt and janchor).
We strip using chamber oscillator coordinates (first variable
oscillator position; second variable circuit position in unmodified
affine clock), removing the site, toric and radial chirp phases.
See `Plane.strip`, `StripTheory` for the calculus. We also give
sheet geometry at positive-charge families (`LegTheory`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## The strip -/

namespace Plane

variable (p : Plane)

/-- Point on the chamber slice. -/
def station (y : K) (v : K × K) : K4 :=
  p.site y (section4 (p.ρ v.2 * v.1) v.2)

/-- Half-square chirp phase per unit charge. -/
def chirp (v : K × K) : K :=
  p.ρ v.2 * difZ p.ρ v.2 1 * v.1 ^ 2 / 2

/-- Strip a field. -/
def strip (l : Label) (y : K) (f : K4 → KC) (v : K × K) : KC :=
  KC.phase (-(l.q * p.chirp v)) * f (p.station y v)

/-- Change in oscillator coordinate under moving frame from y to y+δ. -/
def nudge (δ : K) (v : K × K) : K × K :=
  (v.1 - δ * p.d v.2, v.2)

/-- Transition phase for the frame change. -/
def slip (l : Label) (y δ : K) (v : K × K) : K :=
  (δ ^ 2 * l.q / 2 - δ * (l.b - y * l.q)) * p.W v.2
  + δ * l.q * p.D v.2 * (v.1 - δ * p.d v.2 / 2)

/-- Angular motion of the coordinate. -/
def stir (y : K) (v : K × K) : K :=
  y * difZ p.ξ v.2 1 + difZ p.ρ v.2 1 * v.1

/-- Phase speed. -/
def speed (l : Label) (y : K) (v : K × K) : K :=
  let s := v.2
  let a := p.f s - p.k s * p.ξ s
  let c := 1 / p.ρ s ^ 3 - p.k s * p.ρ s
  let z := p.ρ s * v.1
  (- y * l.b + l.q * y ^ 2 / 2) * (1 / p.A s ^ 2 - p.f s * p.ξ s) +
    l.q / 2 * (2 * y * a * z + y ^ 2 * a * p.ξ s + c * v.1 * z - p.stir y v ^ 2)

/-- Potential with torque β in the chamber. -/
def rail (q β : K) (v : K × K) : K :=
  q ^ 2 * v.1 ^ 2 - 2 * β * q * p.f v.2 * p.ρ v.2 ^ 3 * v.1 + β ^ 2 * p.E v.2

/-- Lower order angular term of oscillator operator. -/
def railLower (σ s : K) : KC :=
  (-p.ρ s ^ 2) •
    ((↑(2 * σ * p.B s / p.A s) : KC) +
      (difZ p.A s 1 / p.A s + difZ p.ρ s 1 / p.ρ s) • KC.I)

theorem strip_add (l : Label) (y : K) (f g : K4 → KC) :
    p.strip l y (f + g) = p.strip l y f + p.strip l y g :=
  funext fun _ => mul_add _ _ _

theorem strip_sub (l : Label) (y : K) (f g : K4 → KC) :
    p.strip l y (f - g) = p.strip l y f - p.strip l y g :=
  funext fun _ => mul_sub _ _ _

theorem strip_mul (l l' : Label) (y : K) (f g : K4 → KC) :
    p.strip (l + l') y (f * g) = p.strip l y f * p.strip l' y g := by
  funext v
  simp only [strip, show (l + l').q = l.q + l'.q from rfl,
    add_mul, neg_add, KC.phase_add, Pi.mul_apply]
  rw [mul_mul_mul_comm]

theorem strip_mul_left {l l' : Label} (h : l'.q = l.q) (y : K) (f g : K4 → KC) :
    p.strip l' y (f * g) = fun v => f (p.station y v) * p.strip l y g v := by
  funext v
  simp only [strip, h, Pi.mul_apply]
  rw [mul_left_comm]

theorem strip_null (y : K) (f : K4 → KC) :
    p.strip 0 y f = fun v => f (p.station y v) := by
  funext v
  simp only [strip, show (0 : Label).q = 0 from rfl, zero_mul, neg_zero,
    KC.phase_zero, one_mul]

end Plane

namespace WF

/-- Support extent of a strip function. -/
def SpanX (a : ℝ) (g : K × K → KC) : Prop :=
  ∀ v, g v ≠ 0 → Price (-a) v.1

/-- Widths in strip variables. -/
def Width2 {A : Type} [Arcs A] (r w : ℝ) (g : K × K → A) : Prop :=
  ∀ v : K × K, Hol g (disc r v.1 ×ˢ disc w v.2)

/-- x-partial in strip. -/
def dX {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (g : K × K → A) (v : K × K) : A :=
  difZ g v (1, 0)

/-- s-partial in strip. -/
def dS {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (g : K × K → A) (v : K × K) : A :=
  difZ g v (0, 1)

/-- Stripped function class, angular twist `m`. -/
structure StripShape (m : K) (g : K × K → KC) : Prop where
  reg : Reg g
  extent : ∃ a, SpanX a g
  twist (x s k : K) (hi : IntK k) :
    g (x, s + k * (2 * K.pi)) = KC.phase (k * (2 * K.pi) * m) * g (x, s)

/-- Identities at one strip `g`. -/
structure StripLaws (p : Plane) (l : Label) (y : K) (f : K4 → KC) (g : K × K → KC) :
    Prop extends StripShape (p.retune y l).ell g where
  price (a : ℝ) : Price a f ↔ Price a g
  detect (X : K4) : f X ≠ 0 ↔ g (p.xiCoord y X, X 3) ≠ 0
  unique {f' : K4 → KC} : Profile l f' → p.strip l y f' = g → f' = f
  transition (z : K) (v : K × K) :
    p.strip l z f v = KC.phase (p.slip l z (y - z) v) * g (p.nudge (y - z) v)
  deriv₀ (v) : p.strip l y (Cal.D 0 f) v = l.b • (KC.I * g v)
  deriv₁ (v) : p.strip l y (Cal.D 1 f) v = l.q • (KC.I * g v)
  deriv₂ (v) : p.strip l y (Cal.D 2 f) v =
    (p.ρ v.2)⁻¹ • dX g v + (l.q * p.stir y v) • (KC.I * g v)
  deriv₃ (v) : p.strip l y (Cal.D 3 f) v =
    dS g v - (p.stir y v / p.ρ v.2) • dX g v + p.speed l y v • (KC.I * g v)
  osc (σ v) :
    p.strip l y (p.osc l σ f) v =
    p.Φ • (-dX (dX g) v + p.rail l.q (l.b - y * l.q) v • g v -
      (2 * l.q * p.ρ v.2 ^ 2) • (KC.I * dS g v) +
      l.q • (p.railLower σ v.2 * g v))

/-- Calculus of the oscillator strip. -/
class StripTheory : Prop where
  laws [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w)
    {l : Label} {f} (hf : Profile l f) (y : K) :
    StripLaws p l y f (p.strip l y f)
  onto [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w)
    (l : Label) (y : K) {g} (hg : StripShape (p.retune y l).ell g) :
    ∃ f, Profile l f ∧ p.strip l y f = g
  moment [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w)
    {f} (hf : Profile 0 f) (y s : K) :
    (∫ᶻ x, f (section4 x s)) = p.ρ s • (∫ᶻ x, p.strip 0 y f (x, s))
  narrow [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w)
    {f} (hf : Profile 0 f) (y : K)
    (width : ∀ x s, Hol (fun t => p.strip 0 y f (x, t)) (disc w s)) :
    UniformZ w (fun s => ∫ᶻ x, f (section4 x s))

  retime [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w)
    (y : K) {a b : K} (ha : Price (-w) (a * y)) (hb : Price (-w) b) :
    Width2 0 w (fun v => KC.phase (a * p.station y v 0 + b * p.station y v 3))
  coarse [Zoom] [Request] [Design] [Forecast] {s : Stage} (hs : s.Valid)
    {l : Label} (hl : l = 0 ∨ s.Audible l) {f} (hf : Profile l f)
    {y : K} (hy : Price (-s.pitchR) y)
    (span : SpanX s.pitchR (s.strip l y f))
    (width : Width2 s.pitchR s.pitchR (s.strip l y f)) :
    UniformZ (3 * s.pitchR) f ∧ (s.Audible l → Wide s.bandR l f)

/-! ## Low boxes and single high legs -/

/-- A convenient key center for the envelope. Adjusting by O(1)
has no effect. -/
def keyCenter (p : Plane) (l : Label) (h : K) : K :=
  -(p.c * l.b ^ 2 / l.q + |l.q| / l.q * p.Φ * h)

namespace Trio

/-- Allowed, including the turn. -/
def Allowed (i : Trio) (w : ℝ) (x : K) : Prop :=
  0 ≤ i.energy x ∨ Price w (i.energy x)

/-- Regularized radial momentum. -/
def mom (i : Trio) (w : ℝ) (x : K) : K :=
  let t := mon w
  let e := i.energy x
  let u := K.smoothTransition ((e - t) / t)
  i.q * K.sqrt (u * e + (1 - u) * t)

/-- Regularized radial phase. -/
def R (i : Trio) (w : ℝ) (x : K) : K :=
  ∫ᶻ z, i.mom w z ∂boxZ 0 x

/-- Single-family high leg phase as seen in chamber `y`, after stripping.
Use signs `t = ±1`; the value `t = 0` strips just the carrier. -/
def leg (i : Trio) (p : Plane) (w : ℝ) (y t : K) (v : K × K) : K :=
  let a := i.y - y
  (- (a ^ 2 * i.q / 2)) * p.W v.2 +
    a * i.q * p.D v.2 * (v.1 - a * p.d v.2 / 2) -
    (i.h + 1 / 2) * p.ψ v.2 +
    t * i.R w (p.nudge a v).1

structure Momentum (i : Trio) (w N : ℝ) : Prop where
  uniform : UniformZ w (i.R w)
  deriv (x : K) : difZ (i.R w) x 1 = i.mom w x
  price (x : K) : Price (-N) (i.mom w x)
  turn {x} (hx : Price w (i.energy x)) :
    Price (-N + w / 2) (i.mom w x)
  shift (x y) (h : Price w (y - x)) : Price (-N + w / 2) (i.mom w y - i.mom w x)
  price_x {x} (hx : i.Allowed w x) : Price 0 x
  shift_allowed {x} (hx : i.Allowed w x) (y) (h : Price w (y - x)) :
    i.Allowed w y
  gap {x} (hx : i.Allowed w x) :
    Price (w - 2 * N) (i.mom w x ^ 2 - i.q ^ 2 * i.energy x)

/-- Leg eikonal and speeds. -/
structure LegLaws (i : Trio) (p : Plane) (w N : ℝ) (y t : K)
    (L : K × K → K) : Prop where
  uniform : UniformZ w L
  price_s (v : K × K) (hx : Price 0 v.1) : Price (-N) (dS L v)
  price_x (v) : Price (-N) (dX L v)
  periodic_s (x : K) : CircuitPeriodic (fun s => dS L (x, s))
  periodic_x (x : K) : CircuitPeriodic (fun s => dX L (x, s))

  velocity (v) : dX L v = (i.y - y) * i.q * p.D v.2 +
    t * i.mom w (p.nudge (i.y - y) v).1
  eikonal (v) :
    let x := (p.nudge (i.y - y) v).1
    dX L v ^ 2 + p.rail i.q ((i.y - y) * i.q) v +
      2 * i.q * p.ρ v.2 ^ 2 * dS L v =
      (t * i.mom w x) ^ 2 - i.q ^ 2 * i.energy x

/-- Particles in the strip representation. -/
def envelope (i : Trio) (p : Plane) (w : ℝ) (σ : K) (l : Label)
    (y t : K) (f : K4 → KC) (v : K × K) : KC :=
  KC.phase (-(σ * i.leg p w y t v)) * p.strip l y f v

/-- Interior sheet. May reach into the turn. -/
structure Sheet (i : Trio) (p : Plane) (w : ℝ) (σ : K) (l : Label)
    (t : K) (f : K4 → KC) : Prop where
  profile : Profile l f
  allowed (X) (hne : f X ≠ 0) : i.Allowed w (p.xiCoord i.y X)
  width (y : K) (hy : Price 0 (i.y - y)) :
    Width2 w w (i.envelope p w σ l y t f)

/-- Turn sheet. -/
structure Bend (i : Trio) (p : Plane) (w N : ℝ) (σ : K) (l : Label)
    (f : K4 → KC) : Prop where
  profile : Profile l f
  turn (X) (hne : f X ≠ 0) : Price w (i.energy (p.xiCoord i.y X))
  width (t : K) (ht : Price 0 t) :
    Width2 (N - w / 2) w (i.envelope p w σ l i.y t f)

end Trio

/-- Two scales of low boxes, and single high family legs. The sheet theorem
`solo` decomposes an entire level window (centered at the representative
family level, key-width exponent `w`, level-width exponent zero).

In particular this is a statement about actual sector fields, not
just about individual Hermite functions or recorded phase supports.
The separated momentum branches are on the two interior sheets;
the bend term covers a turn region of radius exponent `w`. Interior
sheet amplitudes are regular at cost `w` in nearby chamber frames
after the phase is written correctly in each frame. The bend term
needs a finer radial scale but is similarly regular in angle once
the family frame is used. One can assign either momentum sign to
the bend term, which facilitates sector product calculations.
-/
class LegTheory : Prop where
  low [Zoom] {p : Plane} {w : ℝ} (hp : p.Valid w)
    {l : Label} (hq : ExactPrice 0 l.q) {y} (hy : Price 0 (l.pitch - y))
    {f} (hf : Profile l f) {b : ℝ} (lo : 0 ≤ b) (hi : b ≤ w) :
    p.Sector l 0 (keyCenter p l 0) (2 * b) w f ↔
      SpanX b (p.strip l y f) ∧ Width2 b w (p.strip l y f)
  momentum [Zoom] {i : Trio} {w N : ℝ} (hi : i.Large N)
    (hw : 0 < w) (hn : w ≤ N / 100) : i.Momentum w N
  leg [Zoom] {p : Plane} {w N : ℝ} (hp : p.Valid w)
    {i : Trio} (hi : i.Large N) (hw : 0 < w) (hn : w ≤ N / 100)
    {y t} (hy : Price 0 (i.y - y)) (ht : Price 0 t) :
    i.LegLaws p w N y t (i.leg p w y t)
  solo [Zoom] {p : Plane} {w N : ℝ} (hp : p.Valid w)
    {i : Trio} (hi : i.Large N) (hw : 0 < w) (hn : w ≤ N / 100)
    {σ} (hs : σ = 1 ∨ σ = -1)
    {l : Label} (hq : Price 0 (l.q - σ * i.q)) (hy : Price N (l.pitch - i.y))
    {f} (hf : Profile l f)
    (h : p.Sector l i.h (keyCenter p l i.h) 0 w f) :
    ∃ f₁ f₂ f₃, i.Sheet p w σ l 1 f₁ ∧ i.Sheet p w σ l (-1) f₂ ∧
      i.Bend p w N σ l f₃ ∧ f₁ + f₂ + f₃ = f

end WF

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
