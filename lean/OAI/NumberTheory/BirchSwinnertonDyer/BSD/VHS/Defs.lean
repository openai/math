module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
Core definitions for finite-coordinate Hodge flags and variations on plots.
For the local disk estimate see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.schwarz`.
Conventions for any module here: matrices carry the operator norm
for the sup norm (`open scoped Matrix.Norms.Operator`); derivatives of smooth
germs with respect to ℝ. Smooth means all finite orders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Type alias for sequences of subspaces (not required decreasing by definition). -/
abbrev Fil (ι : Type*) := ℤ → Submodule ℂ (ι → ℂ)

/-- Columns with weight at least the filtration index. -/
def colFil (w : ι → ℤ) (g : Matrix ι ι ℂ) : Fil ι :=
  fun p => Submodule.span ℂ (g.col '' {i | p ≤ w i})

/-- Columns of one pure weight. -/
def colPure (w : ι → ℤ) (g : Matrix ι ι ℂ) : Fil ι :=
  fun p => Submodule.span ℂ (g.col '' {i | w i = p})

/-- Pushforward of a filtration. -/
def pushFil {κ : Type*} (A : Matrix κ ι ℂ) (F : Fil ι) : Fil κ :=
  fun p => (F p).map A.mulVecLin

/-- Frame adapted to F. -/
structure Frames (w : ι → ℤ) (F : Fil ι) (g : Matrix ι ι ℂ) : Prop where
  isUnit : IsUnit g
  flag : F = colFil w g

/-- Signed metric in an orthonormal frame. -/
def signature (w : ι → ℤ) : Matrix ι ι ℂ :=
  diagonal fun i => (-1) ^ w i

/-- Orthonormal frame adapted to F. -/
structure Ortho (w : ι → ℤ) (B : Matrix ι ι ℂ) (F : Fil ι) (g : Matrix ι ι ℂ) : Prop
    extends Frames w F g where
  pairing : gᴴ * B * g = signature w

/-- Complex polarized flag. -/
def Polar (w : ι → ℤ) (B : Matrix ι ι ℂ) (F : Fil ι) : Prop :=
  ∃ g, Ortho w B F g

/-- As `Polar`, and conjugation interchanges pure pieces p and -p. -/
def Opposed (w : ι → ℤ) (B : Matrix ι ι ℂ) (F : Fil ι) : Prop :=
  ∃ g, Ortho w B F g ∧ ∀ i, star (g.col i) ∈ colPure w g (-w i)

/-- Exact orthogonality of F^p and F^{1-p} for the bilinear form. -/
def SelfDual (B : Matrix ι ι ℂ) (F : Fil ι) : Prop :=
  ∀ (p : ℤ) (x : ι → ℂ),
    x ∈ F p ↔ ∀ y ∈ F (1 - p), x ⬝ᵥ (B *ᵥ y) = 0

/-- Holomorphic family of flags, expressed by frames. -/
def HolFilAt (w : ι → ℤ) (F : ℂ → Fil ι) (z : ℂ) : Prop :=
  ∃ g : ℂ → Matrix ι ι ℂ, AnalyticAt ℂ g z ∧
    ∀ᶠ t in 𝓝 z, Frames w (F t) (g t)

/-- Griffiths transversality. -/
def HorizAt (F : ℂ → Fil ι) (z : ℂ) : Prop :=
  ∀ (p : ℤ) (v : ℂ → ι → ℂ), AnalyticAt ℂ v z → (∀ᶠ t in 𝓝 z, v t ∈ F t p) →
    deriv v z ∈ F z (p - 1)

/-- Polarized horizontal holomorphic flags on open plots. -/
structure GoodAt (w : ι → ℤ) (B : Matrix ι ι ℂ) (F : ℂ → Fil ι) (z : ℂ) : Prop where
  polar : Polar w B (F z)
  hol : HolFilAt w F z
  horiz : HorizAt F z

variable {w : ι → ℤ} {B : Matrix ι ι ℂ} {F : Fil ι}

lemma Opposed.polar (h : Opposed w B F) : Polar w B F := by
  obtain ⟨g,hg,-⟩ := h
  exact ⟨g,hg⟩

/-- One chosen orthonormal frame; no regularity intended! -/
def polarFrame (w : ι → ℤ) (B : Matrix ι ι ℂ) (F : Fil ι) : Matrix ι ι ℂ :=
  Classical.epsilon (Ortho w B F)

lemma Polar.frame (h : Polar w B F) : Ortho w B F (polarFrame w B F) :=
  Classical.epsilon_spec h

/-- Canonical metric. -/
def polarMetric (w : ι → ℤ) (B : Matrix ι ι ℂ) (F : Fil ι) : Matrix ι ι ℂ :=
  let q := (polarFrame w B F)⁻¹
  qᴴ * q

/-- Canonical grading. -/
def polarGrading (w : ι → ℤ) (B : Matrix ι ι ℂ) (F : Fil ι) : Matrix ι ι ℂ :=
  let g := polarFrame w B F
  g * diagonal (fun i => (w i : ℂ)) * g⁻¹

/-- Pure summands indexed by degree. -/
def polarPure (w : ι → ℤ) (B : Matrix ι ι ℂ) (F : Fil ι) : Fil ι :=
  colPure w (polarFrame w B F)

/-- A moving orthonormal frame in normal gauge to first order:
the Maurer–Cartan matrix has no component within equal weights. -/
structure NormalAt (w : ι → ℤ) (B : Matrix ι ι ℂ) (F : ℂ → Fil ι)
    (z : ℂ) (g : ℂ → Matrix ι ι ℂ) (R : Matrix ι ι ℂ) : Prop where
  ortho : ∀ᶠ t in 𝓝 z, Ortho w B (F t) (g t)
  analytic : AnalyticAt ℝ g z
  derivative : ∀ v : ℂ, fderiv ℝ g z v = g z * (v • R + conj v • Rᴴ)
  lower : ∀ i j, w i ≠ w j - 1 → R i j = 0

/-- Conventional scalar extension on square matrices. -/
abbrev extendMat {R : Type*} [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S] :
    Matrix ι ι R →+* Matrix ι ι S :=
  (algebraMap R S).mapMatrix

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
