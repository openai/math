module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldProfile

/-!
# The oscillator and hard slot

See F E2 (light gauge and the periodic oscillator), ADS jfabric
(hard slots, isolated variation and lifting), jbelt and janchor.

* `Note`: one diagonal entry of the **plane** return operator.
  See `Plane.Λ`, `Plane.dual`, `Plane.wave`. Our complex polarization
  includes 1/2 so it has unit norm in the screen.
* `Rest.answer`: solving at one label with at most one specified
  screen coordinate (a slot). Defined using the range condition;
  crucially this notation does not care which spectral widths we're
  using. It's in Penrose coordinates.
* `Reed`: indexes an isolated frequency root. We absorb the small
  dependence of transverse momentum on temporal frequency into the
  choice of coordinates for finding the root. `Reed.B` agrees
  with the transverse momentum at **key zero**.
* `Keyboard`: frame and scaled background, and isolated-mode recipes
  including slot and normalization at the frequency root.

This file gives definitions, working with the actual fields in K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-! ## Hermite functions

Defined using coherent states, the Gaussian on a rotating phase
circle. Fourier coefficients in angle satisfy the ladder and
eigen-function equations. Pick out level `h` using radius √h,
where that coefficient has largest norm; thus this definition
also works at high levels (moderate nonstandard integers).
-/

namespace Hermite

/-- Rotating Gaussian, angle in turns. -/
def circle (r t x : K) : KC :=
  let a := K.sqrt 2 * r * K.cos (2 * K.pi * t)
  let b := K.sqrt 2 * r * K.sin (2 * K.pi * t)
  (K.exp (-((x - a) ^ 2 / 2)) : K) • KC.phase (b * (x - a / 2))

/-- Coefficient at frequency `h`. -/
def coeff (r h x : K) : KC :=
  ∫ᶻ t, circle r t x * KC.wave (-(h * t)) ∂unitZ

def size (r h : K) : K :=
  K.sqrt (∫ᶻ x, ((coeff r h x).re) ^ 2)

/-- Normalized Hermite function. Intended for integer levels;
made zero below level zero. -/
def H (h x : K) : K :=
  if h < 0 then 0 else (coeff h.sqrt h x).re / size h.sqrt h

/-- Hermite function at scale `1/√|q|`. -/
def scaled (q h x : K) : K :=
  (K.sqrt |q|).sqrt * H h (K.sqrt |q| * x)

end Hermite

/-! ## Indices -/

/-- A voice, including toric frequency. -/
abbrev Note := (K × K) × Voice

def Label.note (l : Label) (i : Voice) : Note := (l.1, i)

/-- Reduced index: transverse frequency at key zero,
charge, spin, level. -/
abbrev Reed := (K × K) × K × K

namespace Reed

variable (r : Reed)

abbrev B := r.1.1
abbrev q := r.1.2
abbrev spin := r.2.1
abbrev level := r.2.2

/-- Spin ±1, level a nonnegative integer. -/
structure Valid : Prop where
  spin : r.spin = 1 ∨ r.spin = -1
  int : IntK r.level
  nonneg : 0 ≤ r.level

def opp : Reed := (-r.1, -r.spin, r.level)

end Reed

namespace Note

variable (n : Note)

abbrev b := n.1.1
abbrev q := n.1.2
abbrev spin := n.2.spin
abbrev level := n.2.level
abbrev key := n.2.key
abbrev pitch := n.b / n.q

/-- Label with the full key as twist. -/
def lab : Label := (n.1, n.key)

/-- For the zeroth order (plane) formula. -/
def flat : Reed := (n.1, n.spin, n.level)

abbrev Valid := n.flat.Valid

def opp : Note := (-n.1, n.2.opp)

end Note

namespace Frame

variable (f : Frame)

/-- Index constant under varying temporal frequency. -/
def reed (n : Note) : Reed :=
  ((n.b - f.α * f.ct / f.τ * n.key, n.q), n.spin, n.level)

/-- Note at the given key. -/
def play (r : Reed) (k : K) : Note :=
  ((r.B + f.α * f.ct / f.τ * k, r.q), r.spin, r.level, k)

/-- Vary temporal frequency by δ. -/
def slide (δ : K) (n : Note) : Note :=
  ((n.b + f.α * f.ct * δ, n.q), n.spin, n.level, n.key + f.τ * δ)

/-- Shift the carrier in temporal frequency. -/
def modulate (δ : K) (u : MF) : MF :=
  fun X => KC.phase (δ * f.t X) • u X

end Frame

/-! ## Plane spectra and waves -/

namespace Plane

variable (p : Plane)

/-- Key at the plane zero, for transverse frequency B. -/
def baseKey (r : Reed) : K :=
  -(p.c * r.B ^ 2 / r.q + r.spin * p.Ω + |r.q| / r.q * p.Φ * (r.level + 1 / 2))

/-- Leading note at the plane zero. -/
def baseNote (r : Reed) : Note :=
  (r.1, r.spin, r.level, p.baseKey r)

/-- Diagonal number of the oscillator. -/
def Λ (n : Note) : K := n.key - p.baseKey n.flat

/-- Scalar wave. -/
def basis (n : Note) (X : K4) : KC :=
  let s := X 3
  let t := (X 2 - n.pitch * p.ξ s) / p.ρ s
  (Hermite.scaled n.q n.level t / K.sqrt (p.A s * p.ρ s)) • KC.phase (p.phase n.lab n.spin X)

/-- Circular polarization covector: dx + iσ a dY. -/
def pol (σ a : K) : Fin 4 → KC := ![(σ * a) • KC.I, 0, 1, 0]

/-- Circular polarization tensor, with factor 1/2. -/
def circ (σ a : K) : KM :=
  Matrix.of fun i j => pol σ a i * pol σ a j / 2

/-- Screen dual. Supported just on the screen slots; includes
density and change-of-clock factor. -/
def dual (n : Note) : MF :=
  fun X =>
    let s := X 3
    (p.A s / (p.Φ * p.ρ s ^ 2)) • p.basis n X • circ n.spin ((p.A s)⁻¹)

/-- Circular derivative at label. -/
def circD (l : Label) (σ : K) (u : K4 → KC) (X : K4) : KC :=
  Cal.D 2 u X - (σ * (l.b - p.B (X 3) * X 2 * l.q) / p.A (X 3)) • u X

/-- Extend a circular screen component in light gauge,
solving the divergence constraint. In `div h`, with
`V = pol σ A`, the screen components say
`(V^sharp u) V + i q v V = 0`. The s-component says
`V^sharp v + i q w + (A'/A) u = 0`.

The whole tensor includes a factor 1/2 as in `circ`. -/
def extend (l : Label) (σ : K) (u : K4 → KC) : MF :=
  let v (X : K4) := KC.I * p.circD l σ u X / l.q
  fun X =>
    let a := p.A (X 3)
    let w := KC.I * (p.circD l σ v X + (difZ p.A (X 3) 1 / a) • u X) / l.q
    let e := ![0, 0, 0, (1 : KC)]
    u X • circ σ a + (v X / 2) • EE.sym (pol σ a) e + (w / 4) • EE.sym e e

/-- Full plane wave. Its tested linear density is the screen dual
times 2qΛ. -/
def wave (n : Note) : MF :=
  p.extend n.lab n.spin (p.basis n)

end Plane

/-! ## Solving at a label

A solution is clean if the problem with that solution as source
(and zero observation goal) in turn has a solution. By Green's
identity a clean solution field is orthogonal to invisible fields
in the kernel of the slot problem. This uniquely specifies the
solution and allows for very simple notation for solving, without
mentioning the spectral width chosen for the calculation.

The slot is specified by its dual field; take it zero for a problem
with no slot.
-/

/-- Observed coefficient. -/
def listen (Y u : MF) : KC := couple (bar Y) u

namespace Rest

variable (G : Rest)

/-- Solution `u` and residual coefficient `s`, given slot `Y`,
source `f` and observation goal `a`. -/
structure Solution (l : Label) (Y f : MF) (a : KC) (u : MF) (s : KC) : Prop where
  profile : Profile l u
  light : Light u
  eqn : keepOff 1 (G.L u + f) = s • Y
  obs : listen Y u = a
  noSlot : Y = 0 → s = 0

/-- Clean solution, including profile conditions on the inputs. -/
structure Clean (l : Label) (Y f : MF) (a : KC) (u : MF) (s : KC) : Prop
    extends G.Solution l Y f a u s where
  slot : Profile l Y
  source : Profile l f
  clean : ∃ v t, G.Solution l Y u 0 v t

/-- Get a clean solution (when possible). There is no need to even
refer to the label, as any input field, if nonzero, carries all the
label information. -/
def answer (Y f : MF) (a : KC) : MF × KC :=
  Classical.epsilon fun z => ∃ l, G.Clean l Y f a z.1 z.2

/-- Scalar response with goal one and zero source (real part). -/
def impedance (Y : MF) : K := (G.answer Y 0 1).2.re

end Rest

/-! ## The isolated slots

The residual coefficient in a slot, for the column with zero
source and slot value one, is real by the variational identity.
The slope of this coefficient at a frequency root determines
an amplitude normalization. We fix it once, **at the root**.

We use a pin at the plane value key, with a carrier instead of
the moving key convention. This amounts to keeping the pin fixed
when varying the temporal frequency: it is transported trivially
by modulation.
-/

/-- Background and frame for isolated-slot calculations, in
Penrose coordinates. -/
structure Keyboard extends Frame where
  G : Rest

namespace Keyboard

variable (t : Keyboard)

/-- Raw (not slope normalized) pin. -/
def rawPin (n : Note) : MF :=
  let j := t.baseNote (t.reed n)
  fun X => KC.phase ((n.b - j.b) * X 0 + (n.key - j.key) * X 3) • t.dual j X

/-- Residual for the raw pin. -/
def rawD (n : Note) : K := t.G.impedance (t.rawPin n)

/-- Frequency root, in key coordinate. The nearest zero criterion
specifies it in the regime of isolated roots. Only values near the
plane root matter. -/
def root (r : Reed) : K :=
  Classical.epsilon fun k =>
    t.rawD (t.play r k) = 0 ∧
    ∀ j, t.rawD (t.play r j) = 0 → |k - t.baseKey r| ≤ |j - t.baseKey r|

def center (r : Reed) : Note := t.play r (t.root r)

/-- Offset from the isolated root, in temporal frequency. -/
def bias (n : Note) : K := (n.key - t.root (t.reed n)) / t.τ

/-- Raw slope in temporal frequency. -/
def slope (r : Reed) : K :=
  difZ (fun δ => t.rawD (t.slide δ (t.center r))) 0 1

/-- Normalization factor for wave amplitude. -/
def r₀ (r : Reed) : K := (K.sqrt |t.slope r|)⁻¹

/-- Normalized slot dual. -/
def pin (n : Note) : MF := (t.r₀ (t.reed n))⁻¹ • t.rawPin n

/-- Normalized wave and residual coefficient at this slot. -/
def X (n : Note) : MF := (t.G.answer (t.pin n) 0 1).1

def d (n : Note) : K := t.G.impedance (t.pin n)

/-- Leading plane model. -/
def ideal : Keyboard := ⟨{ t.toFrame with α := 0 }, t.rest⟩

end Keyboard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
