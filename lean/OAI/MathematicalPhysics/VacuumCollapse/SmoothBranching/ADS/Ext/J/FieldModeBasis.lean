module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand

/-!
# The oscillator transform

Vocabulary and properties for Fourier-Hermite analysis at glider stations.
Following F E2, we Fourier analyze in the angle **after** changing to the
Floquet clock. In `K` we have exact frequency cutoffs at a given price.
Both the oscillator level and the angular frequency have this property.
The radial functions, too, have exact support at the energy scale.

* `Hermite.Laws`: oscillator properties.
* `Plane.radial`, `Plane.coeff`: angular and full transforms.
* `Plane.osc`: scalar oscillator operator in plane coordinates.
* `Plane.Sector`, `Plane.SpectralLaws`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom]

/-! ## Radial oscillator -/

namespace Hermite

structure Laws : Prop where
  zero_pos : 0 < H 0 0
  zero_unit : ExactPrice 0 (H 0 0)
  ground (x : K) : H 0 x = H 0 0 * K.exp (-(x ^ 2 / 2))
  regular {l : K} (hi : IntK l) (hp : 0 ≤ l)
    {P : ℝ} (hP : 0 ≤ P) (hl : Price (-P) l) :
    UniformZ (P / 2) (H l)
  short {l : K} (hi : IntK l) (hp : 0 ≤ l)
    {P : ℝ} (hP : 0 ≤ P) (hl : Price (-P) l)
    {x : K} (hne : H l x ≠ 0) :
    Price (-(P / 2)) x
  crude {l : K} (hi : IntK l) (hp : 0 ≤ l)
    {P : ℝ} (hP : 0 ≤ P) (hl : Price (-P) l) :
    Price (-(P / 2)) (H l)
  lifts : LiftsOn (fun z : K × K => H z.1 z.2) {z | IntK z.1}
  orthonormal {l m : K} (hi : IntK l) (hp : 0 ≤ l) (mi : IntK m) (mp : 0 ≤ m) :
    (∫ᶻ x, H l x * H m x) = if l = m then 1 else 0
  reflection {l : K} (hi : IntK l) (hp : 0 ≤ l) (x : K) :
    H l (-x) = K.cos (K.pi * l) * H l x
  down {l : K} (hi : IntK l) (hp : 0 ≤ l) (x : K) :
    x * H l x + difZ (H l) x 1 = K.sqrt (2 * l) * H (l - 1) x
  up {l : K} (hi : IntK l) (hp : 0 ≤ l) (x : K) :
    x * H l x - difZ (H l) x 1 = K.sqrt (2 * (l + 1)) * H (l + 1) x
  eigen {l : K} (hi : IntK l) (hp : 0 ≤ l) (x : K) :
    difZ (fun z => difZ (H l) z 1) x 1 = (x ^ 2 - (2 * l + 1)) * H l x

end Hermite

/-! ## Scalar transforms

Use the `Plane.phase` formula also with spin zero (spin can always
be changed by putting in an angular phase). We specify radii by
price costs: `R` is an angular frequency cost, `P` the radial
energy cost.
-/

namespace Plane

variable (p : Plane)

/-- Normal oscillator coordinate around pitch `y`. -/
def xiCoord (y : K) (X : K4) : K :=
  (X 2 - y * p.ξ (X 3)) / p.ρ (X 3)

/-- Clock derivative. -/
def clockRate (s : K) : K :=
  1 / (p.Φ * p.ρ s ^ 2)

/-- Angular transform: integrate against the phase at fixed oscillator
coordinate. In the label, specify an actual key (not the twist class). -/
def radial (l : Label) (σ : K) (f : K4 → KC) (x : K) : KC :=
  ∫ᶻ t,
    let s := 2 * K.pi * t
    let X := section4 (p.ρ s * x + l.pitch * p.ξ s) s
    (p.clockRate s * K.sqrt (p.A s * p.ρ s)) •
      (KC.phase (-p.phase l σ X) * f X)
    ∂unitZ

/-- Inverse angular transform on one radial function. The label
includes the key. -/
def emit (l : Label) (σ : K) (v : K → KC) (X : K4) : KC :=
  (K.sqrt (p.A (X 3) * p.ρ (X 3)))⁻¹ •
    (KC.phase (p.phase l σ X) * v (p.xiCoord l.pitch X))

/-- Oscillator coefficient. The note gives level, key and spin.
Equals the level's Hermite coefficient of the radial map. -/
def coeff (n : Note) (f : K4 → KC) : KC :=
  pave fun X => (p.A (X 3) * p.clockRate (X 3)) •
    (conj (p.basis n X) * f X)

/-- The scalar oscillator operator: the negative spin wave operator
after dividing by the clock rate. It acts on functions at the label,
and does not use the twist explicitly. -/
def osc (l : Label) (σ : K) (f : K4 → KC) (X : K4) : KC :=
  let x := X 2
  let s := X 3
  let V := ((l.b - p.B s * x * l.q) / p.A s) ^ 2
    - p.C s * x ^ 2 * l.q ^ 2 - 2 * σ * l.q * p.B s / p.A s
  (p.clockRate s)⁻¹ •
    (V • f X - Cal.D 2 (Cal.D 2 f) X -
      l.q • (KC.I * (2 * Cal.D 3 f X + (difZ p.A s 1 / p.A s) • f X)))

/-- Spectral region for a scalar field at a label. Levels about h₀ at
cost L; keys about k₀ at cost W. The convention tests spin zero. -/
def Sector (l : Label) (h₀ k₀ : K) (L W : ℝ) (f : K4 → KC) : Prop :=
  ∀ ⦃h k : K⦄, IntK h → 0 ≤ h → IntK (k - l.ell) →
    p.coeff (l.1, 0, h, k) f ≠ 0 →
    Price (-L) (h - h₀) ∧ Price (-W) (k - k₀)

def MatrixSector (l : Label) (h₀ k₀ : K) (L W : ℝ) (f : MF) : Prop :=
  ∀ i j, p.Sector l h₀ k₀ L W (fun X => f X i j)

end Plane

/-- A window big enough for this label and geometry. -/
structure FitsWindow (w P R : ℝ) (l : Label) : Prop where
  geometry : w ≤ R
  nonneg : 0 ≤ P
  radial : P ≤ R
  charge : l.q ≠ 0
  offset : Price (-P) (l.b ^ 2 / l.q)

namespace Plane

/-- Laws at one label, for a profile. No window assumed. -/
structure Analysis (p : Plane) (l : Label) (σ : K) (f : K4 → KC) : Prop where
  radial_reg : J.Reg (p.radial l σ f)
  lifts_radial :
    Lifts (fun z : K × K => p.radial (l.1, z.1) σ f z.2)
  lifts_coeff :
    LiftsOn (fun z : K × K => p.coeff (l.1, σ, z.1, z.2) f) {z | IntK z.1}
  coeff_radial {h : K} (hi : IntK h) :
    p.coeff (l.1, σ, h, l.ell) f =
      ∫ᶻ x, Hermite.scaled l.q h x • p.radial l σ f x
  expand_angle (X : K4) :
    (∫ᶻ j, p.emit (l.1, l.ell + j) σ (p.radial (l.1, l.ell + j) σ f) X ∂gridZ) = f X
  expand_radial (x : K) :
    (∫ᶻ h, Hermite.scaled l.q h x • p.coeff (l.1, σ, h, l.ell) f ∂gridZ) =
      p.radial l σ f x
  expand (X : K4) :
    (∫ᶻ z,
        p.coeff (l.1, σ, z.1, l.ell + z.2) f * p.basis (l.1, σ, z.1, l.ell + z.2) X
      ∂(gridZ : MeasureZ (K × K))) = f X
  radial_osc (x : K) :
    p.radial l σ (p.osc l σ f) x =
      p.Φ • ((l.q ^ 2 * x ^ 2) • p.radial l σ f x -
        difZ (fun z => difZ (p.radial l σ f) z 1) x 1)
        + (2 * l.q * p.tune l σ) • p.radial l σ f x
  coeff_osc {h : K} (hi : IntK h) :
    p.coeff (l.1, σ, h, l.ell) (p.osc l σ f) =
      (2 * l.q * p.Λ (l.1, σ, h, l.ell)) • p.coeff (l.1, σ, h, l.ell) f
  /-- Crude cutoffs for using the expansions with finite boxes. -/
  supports : ∃ r : ℝ, ∀ h k : K, IntK h → IntK (k - l.ell) →
    (p.coeff (l.1, σ, h, k) f ≠ 0 → Price r h ∧ Price r k) ∧
    (∀ x, p.radial (l.1, k) σ f x ≠ 0 → Price r k ∧ Price r x)

/-- Laws at a single note. -/
structure BasisAnalysis (p : Plane) (n : Note) : Prop where
  profile : Profile n.lab (p.basis n)
  coeff {h k : K} (hi : IntK h) (hk : IntK (k - n.key)) :
    p.coeff (n.1, n.spin, h, k) (p.basis n) =
      if h = n.level ∧ k = n.key then 1 else 0
  osc : p.osc n.lab n.spin (p.basis n) = (2 * n.q * p.Λ n) • p.basis n

/-- Spectral provenance. -/
structure Region (p : Plane) (l : Label) (h₀ k₀ : K) (L W : ℝ)
    (f : K4 → KC) : Prop where
  spin {σ : K} (hσ : Price 0 σ) {h k : K}
    (hi : IntK h) (hk : IntK (k - l.ell))
    (hne : p.coeff (l.1, σ, h, k) f ≠ 0) :
    Price (-L) (h - h₀) ∧ Price (-W) (k - k₀)
  key {σ : K} (hσ : Price 0 σ) {k : K} (hk : IntK (k - l.ell))
    (hne : p.radial (l.1, k) σ f ≠ 0) :
    Price (-W) (k - k₀)
  deriv (i : Fin 4) : p.Sector l h₀ k₀ L W (Cal.D i f)
  x_mul : p.Sector l h₀ k₀ L W (fun X => X 2 • f X)
  angle_mul (u : K → KC) (hu : UniformZ W u)
    (per : ∀ s k, IntK k → u (s + k * (2 * K.pi)) = u s) :
    p.Sector l h₀ k₀ L W (fun X => u (X 3) * f X)

/-- Tensor wave formulas. -/
structure WaveAnalysis (p : Plane) (n : Note) : Prop where
  wave_profile : Profile n.lab (p.wave n)
  dual_profile : Profile n.lab (p.dual n)
  wave_light : Light (p.wave n)
  dual_light : Light (p.dual n)
  density : keepOff 1 (p.rest.L (p.wave n)) = (2 * n.q * p.Λ n) • p.dual n
  meter (s : K) :
    (∫ᶻ x, EE.pair (bar (p.dual n) (section4 x s)) (p.wave n (section4 x s)))
      = (p.clockRate s : KC)
  obs : listen (p.dual n) (p.wave n) = 1
  opp_wave : p.wave n.opp = bar (p.wave n)
  opp_dual : p.dual n.opp = bar (p.dual n)
  rev_wave : revF (p.wave n) = bar (p.wave n)
  rev_dual : revF (p.dual n) = bar (p.dual n)

/-- Facts from scalar and tensor spectral analysis. -/
structure SpectralLaws (p : Plane) (w : ℝ) : Prop where
  analysis {l : Label} (q : l.q ≠ 0) {f : K4 → KC} (hf : Profile l f) (σ : K) :
    Analysis p l σ f
  basis {n : Note} (q : n.q ≠ 0) (hi : IntK n.level) (hp : 0 ≤ n.level) :
    BasisAnalysis p n
  wave {n : Note} (q : n.q ≠ 0) (valid : n.Valid) :
    WaveAnalysis p n
  region {l : Label} (q : l.q ≠ 0) {f : K4 → KC} (hf : Profile l f)
    {h₀ k₀ : K} {L W : ℝ} (hL : 0 ≤ L) (hW : w ≤ W)
    (hs : p.Sector l h₀ k₀ L W f) :
    Region p l h₀ k₀ L W f
  basis_sector {n : Note} (q : n.q ≠ 0) (hi : IntK n.level) (hp : 0 ≤ n.level)
    (spin : Price 0 n.spin) : p.Sector n.lab n.level n.key 0 w (p.basis n)
  wave_sector {n : Note} (q : n.q ≠ 0) (valid : n.Valid) :
    p.MatrixSector n.lab n.level n.key 0 w (p.wave n) ∧
    p.MatrixSector n.lab n.level n.key 0 w (p.dual n)
  window_iff {l : Label} {P R : ℝ} (fit : FitsWindow w P R l)
    {f : K4 → KC} (hf : Profile l f) :
    Window P R l f ↔ p.Sector l 0 0 P R f
  lifts_basis : LiftsOn (fun z : Note × K4 => p.basis z.1 z.2)
    {z | z.1.q ≠ 0 ∧ IntK z.1.level}
  lifts_wave : LiftsOn (fun z : Note × K4 => p.wave z.1 z.2)
    {z | z.1.q ≠ 0 ∧ z.1.Valid}
  lifts_dual : LiftsOn (fun z : Note × K4 => p.dual z.1 z.2)
    {z | z.1.q ≠ 0 ∧ z.1.Valid}
  site_basis {n : Note} (q : n.q ≠ 0) (b : K) :
    let l' := p.retune b n.lab
    p.centered b (p.basis n) = p.basis (l'.1, n.spin, n.level, l'.ell)

end Plane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
