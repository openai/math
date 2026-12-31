module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.FourthTameDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Short
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# Local WKB amplitudes

Used in ELaunch, ERun (seam atoms) and EDrop.

* `Lot`: a short slab with a plane eikonal from a seam.
* `Pack`: supports along a tube (compact set of labels), with
  all fixed-order derivative bounds.
* Single diagonal wave: leading transport `T` and full conjugated
  operator `Q`. The latter is a contractive perturbation of the former
  in amplitudes when the frequency is sufficiently high.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB

set_option autoImplicit false

open Wave Filter
open scoped Topology

/-! ## Differential operators on amplitudes

For the wave operator on the LHS (time-time second derivative minus
acceleration). More generally `op τ` uses any coefficient τ for the
time-time term; set τ=0 for the off-diagonal operator within `Twin`.
-/

variable {ι : Type}

section Diff

/-- Symmetrized matrix of second-order coefficients. -/
def ell (τ : ℝ) (q : WP) : Mat 4 :=
  Fin.cons (X.cons τ (-q.d)) fun i =>
    X.cons (-q.d i) fun j => -(q.c i j + q.c j i) / 2

/-- Spacetime gradient. -/
def cov (φ : X 4 → ℝ) (x : X 4) : X 4 :=
  fun i => pd i φ x

/-- Eikonal defect. -/
def eik (τ : ℝ) (P : LinearEq ι) (φ : X 4 → ℝ) (x : X 4) : ℝ :=
  (ell τ (P x).p).bil (cov φ x) (cov φ x)

/-- Complex modulation by signed frequency M. -/
def carrier (φ : X 4 → ℝ) (M : ℝ) (x : X 4) : ℂ :=
  Complex.exp (Complex.I * M * φ x)

/-- WKB wave: modulate an amplitude at signed frequency `M`. -/
def wave (φ : X 4 → ℝ) (M : ℝ) (a : X 4 → ι → ℂ) (x : X 4) : ι → ℂ :=
  carrier φ M x • a x

variable [Fintype ι] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def op (τ : ℝ) (P : LinearEq ι) (a : X 4 → ι → F) (x : X 4) : ι → F :=
  τ • pds [0, 0] a x - (P x).acc a x

/-- `T` with variable time-time coefficient. -/
def trans (τ : ℝ) (P : LinearEq ι) (φ : X 4 → ℝ)
    (a : X 4 → ι → F) (x : X 4) : ι → F :=
  let l := ell τ (P x).p
  let ξ := cov φ x
  let w := l.mv ξ
  (∑ i, (2 * w i) • pd i a x)
    + (∑ i, ∑ j, l i j * pds [i, j] φ x) • a x
    - fun k => ∑ i, ∑ j, (ξ i * (P x).low (some i) k j) • a x j

/-- Leading transport operator for the wave equation. -/
def T (P : LinearEq ι) (φ : X 4 → ℝ) (a : X 4 → ι → F) : X 4 → ι → F :=
  trans 1 P φ a

/-- Conjugated operator divided by i M, including eikonal term. -/
def expand (τ : ℝ) (P : LinearEq ι) (φ : X 4 → ℝ) (M : ℝ)
    (a : X 4 → ι → ℂ) (x : X 4) : ι → ℂ :=
  (Complex.I * M * eik τ P φ x) • a x +
    trans τ P φ a x +
    (Complex.I * M)⁻¹ • op τ P a x

/-- Normalized conjugated operator for the wave equation
(using eikonal cancellation). -/
def Q (P : LinearEq ι) (φ : X 4 → ℝ) (M : ℝ)
    (a : X 4 → ι → ℂ) (x : X 4) : ι → ℂ :=
  T P φ a x + (Complex.I * M)⁻¹ • Twin.single P a x

end Diff

/-! ## Lot and tube -/

/-- Geometry for short WKB. For the hypotheses see `Good`. -/
structure Lot where
  /-- Short slab, with exact metric. -/
  b : Seam.Slab
  /-- Seam time. -/
  s : ℝ
  /-- Initial spatial phase gradient (normalized to order one). -/
  p : X 3
  /-- Compact labels at seam. -/
  D : Set (X 3)
deriving Inhabited

namespace Lot
variable (l : Lot)

/-- Slab without spatial restriction. -/
def all : Set (X 4) :=
  {x | x 0 ∈ l.b.I}

def tube : Set (X 4) :=
  {x | x ∈ l.all ∧ ∃ y ∈ l.D, Seam.endpt l.b.g l.s (y, l.p) (x 0) = x}

def φ : X 4 → ℝ :=
  Seam.plane l.b.g l.s l.p

end Lot

section Pack

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Packages smoothness, amplitude size (power `c`), cost of derivatives
(`σ` per derivative), and support in tube `T`, all tested in `d`. -/
structure Pack (K : Scale) (d T : ℋ (Set E)) (σ c : ℝ) (a : ℋ (E → F)) : Prop where
  tame (x : ℋ E) : Ev (x ∈ d) → K.Tame x σ c a
  localize (x : ℋ E) : Ev (x ∈ d) → Ev (x ∉ T) → Ev (a =ᶠ[𝓝 x] 0)

/-- Spacetime amplitudes. -/
abbrev Amp (K : Scale) (l : ℋ Lot) (σ c : ℝ) (a : ℋ (X 4 → F)) : Prop :=
  Pack K l.all l.tube σ c a

/-- Amplitudes at seam. -/
abbrev Seed (K : Scale) (l : ℋ Lot) (σ c : ℝ) (a : ℋ (X 3 → F)) : Prop :=
  Pack K Set.univ l.D σ c a

end Pack

/-- A good lot. `R` is the scale for shortness,
`K` the (typically faster) scale for frequency estimates,
`σ ≥ 0` the symbol cap. -/
structure Good (R K : Scale) (l : ℋ Lot) (σ : ℝ) : Prop extends Seam.Rich R K σ l.b where
  nonneg : 0 ≤ σ
  opened : Ev (IsOpen l.b.I)
  seam : Ev (l.s ∈ l.b.I)
  mag : R.Mag 0 l.p
  compact : Ev (IsCompact l.D)
  inside : Ev (l.D ⊆ Metric.closedBall l.b.x (l.b.r / 4))

/-- Healthy diagonal wave equation. -/
structure Pilot [Fintype ι] (R K : Scale) (l : ℋ Lot) (σ : ℝ)
    (P : ℋ (LinearEq ι)) : Prop extends Good R K l σ where
  wp : Ev (∀ x ∈ l.b.zone, (P x).p = wpOf (l.b.g x))
  tame (x : ℋ (X 4)) : Ev (x ∈ l.b.zone) → K.Tame x σ 0 P
  low (x : ℋ (X 4)) : Ev (x ∈ l.b.zone) → R.Bd 0 (P x)

/-- The unweighted domain testing the whole time slab. -/
def slab (K : Scale) (l : ℋ Lot) : View K (X 4) :=
  View.of K l.all

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB
