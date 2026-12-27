module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Test for Hodge filtration in terms of integrals

A termwise, cochain-level witness of Hodge filtration (`FWitness`).
Intended use: on a smooth cubical singular cocycle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Space

set_option autoImplicit false
open Filter
open scoped Topology ContDiff ComplexConjugate

variable {R : Type} [CommRing R] (X : Space R) (r : R →+* ℂ) {n : ℕ}

/-! ### Analytic geometry via plots on points -/

/-- Holomorphic at y, by locally factoring through affine points. -/
def Plot (φ : (Fin n → ℂ) → X.pt r) (y : Fin n → ℂ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (a : R →+* A) (p : X.pt a)
    (i : (Fin n → ℂ) → A →+* ℂ) (h : ∀ t, (i t).comp a = r),
    (∀ f : A, AnalyticAt ℂ (fun t => i t f) y) ∧
    ∀ᶠ t in 𝓝 y, φ t = X.map (i t) (h t) p

/-- Smooth map, locally by composing a smooth map with a plot. -/
def SmoothPlot (g : (Fin n → ℝ) → X.pt r) : Prop :=
  ∀ x, ∃ (m : ℕ) (f : (Fin n → ℝ) → Fin m → ℂ) (φ : (Fin m → ℂ) → X.pt r),
    X.Plot r φ (f x) ∧
    ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ f t ∧ g t = φ (f t)

def cut {Z : Type} (g : (Fin n → ℝ) → Z) : (Fin n → unitInterval) → Z :=
  fun x => g (fun i => x i)

/-- With globally smooth extension. -/
def SmoothCube (c : (Fin n → unitInterval) → X.pt r) : Prop :=
  ∃ g, X.SmoothPlot r g ∧ cut g = c

def AnalyticOpen (U : Set (X.pt r)) : Prop :=
  ∀ (m : ℕ) (φ : (Fin m → ℂ) → X.pt r) y,
    φ y ∈ U → X.Plot r φ y → ∀ᶠ t in 𝓝 y, φ t ∈ U

/-! ### Smooth-logarithmic local formulas -/

inductive Kind
  | plain | bar | log
  deriving DecidableEq

/-- One term in a smooth-logarithmic expression. -/
structure Term (Z : Type) (n : ℕ) where
  coeff : Z → ℂ
  u : Fin n → Z → ℂ
  kind : Fin n → Kind

/-- Coefficient is smooth, functions to differentiate are holomorphic.
For log factors, the function is required not to vanish on A (image from source).
At least p holomorphic factors (plain or log). -/
def Term.Valid (w : Term (X.pt r) n) (A U : Set (X.pt r)) (p : ℤ) : Prop :=
  (∀ (m : ℕ) (φ : (Fin m → ℂ) → X.pt r) y,
    φ y ∈ U → X.Plot r φ y →
      ContDiffAt ℝ ∞ (w.coeff ∘ φ) y ∧ ∀ i, AnalyticAt ℂ (w.u i ∘ φ) y) ∧
  (∀ i, w.kind i = .log → ∀ z ∈ A ∩ U, w.u i z ≠ 0) ∧
  p ≤ (Finset.univ.filter (fun i => w.kind i ≠ .bar)).card

/-- Integrand on a cube: pullback of coeff times wedge of differentials.
The three kinds give respectively du, d(conj u), du/u. -/
def Term.integrand {Z : Type} (w : Term Z n) (g : (Fin n → ℝ) → Z)
    (x : Fin n → ℝ) : ℂ :=
  w.coeff (g x) * (Matrix.of fun i j =>
    let d := fderiv ℝ (w.u i ∘ g) x (Pi.single j 1)
    match w.kind i with
    | .plain => d
    | .bar => conj d
    | .log => d / w.u i (g x)).det

open AlgebraicGeometry in
def SmoothProper : Prop :=
  ∃ m : X.Model, Smooth m.obj.hom ∧ IsProper m.obj.hom

/-- Test for F^p on (smooth) cubical cochains.
Use *some* map to a smooth proper quasi-projective Y, and require locally around
each point of Y that the cochain is given by integrating a smooth-logarithmic expression. -/
def FWitness (p : ℤ) {n : ℕ} (v : ((Fin n → unitInterval) → X.pt r) → ℂ) : Prop :=
  ∃ (Y : Space ℂ) (_ : Y.OnSite ∧ Y.SmoothProper) (j : (X.bc r).Hom Y),
    let f : X.pt r → Y.pt (.id ℂ) := j.app (.id ℂ)
    ∀ y, ∃ U, y ∈ U ∧ Y.AnalyticOpen _ U ∧
      ∃ terms : List (Term (Y.pt (.id ℂ)) n),
        (∀ w ∈ terms, Term.Valid Y _ w (Set.range f) U p) ∧
        ∀ g, X.SmoothPlot r g → (∀ x, f (cut g x) ∈ U) →
          v (cut g) = ∫ t in Set.Icc (0 : Fin n → ℝ) 1,
            (terms.map (fun w => w.integrand (f ∘ g) t)).sum

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Space
