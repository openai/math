module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Fourier conventions

Basic definitions for analysis in `X d` (real coordinate space with sup norm)
and on the 2π-periodic torus.
We work on its cover to keep all calculus ordinary. Distributions on the torus
are represented by their Fourier coefficients; the growth predicate is separate.
All operations are total (in particular, series and integrals are zero on
divergence); their identities can of course require regularity hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory
open scoped Real ContDiff ComplexConjugate

/-- Frequency lattice. -/
abbrev Z (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-- Lattice embedding (frequencies). -/
def lat (k : Z d) : X d := fun i => k i

/-- Spatial period. -/
def step (k : Z d) : X d := (2 * π) • lat k

/-- Offset Japanese bracket; `br` for offset one. -/
def brR (r : ℝ) (x : X d) : ℝ := √(r^2 + dotProduct x x)

def br (x : X d) : ℝ := brR 1 x

/-- Lattice weight. -/
def wt (k : Z d) : ℝ := br (lat k)

/-- Volume normalization factor. -/
def cvol (d : ℕ) : ℝ := ((2 * π)^d)⁻¹

/-- Plane wave. -/
def wave (ξ x : X d) : ℂ := Complex.exp (Complex.I * dotProduct ξ x)

/-- Euclidean Fourier transform. -/
def ft (f : X d → ℂ) (ξ : X d) : ℂ := ∫ x, wave (-ξ) x * f x

/-- Inverse Euclidean Fourier transform. -/
def ift (f : X d → ℂ) (x : X d) : ℂ := cvol d • ∫ ξ, wave ξ x * f ξ

/-- Half-open fundamental cube. -/
def cube (d : ℕ) : Set (X d) := {x | ∀ i, x i ∈ Set.Ioc (-π) π}

/-- Haar probability measure on the torus, implemented on a fundamental domain. -/
def μ (d : ℕ) : Measure (X d) :=
  ENNReal.ofReal (cvol d) • volume.restrict (cube d)

/-- Periodicity. -/
def Per {A : Sort*} (f : X d → A) : Prop := ∀ (x : X d) (k : Z d), f (x + step k) = f x

/-- Periodization by summation over translates. -/
def roll {A : Type*} [AddCommMonoid A] [TopologicalSpace A] (f : X d → A) (x : X d) : A :=
  ∑' k : Z d, f (x + step k)

/-- Periodic saturation. -/
def orbit (s : Set (X d)) : Set (X d) := {x | ∃ k : Z d, x + step k ∈ s}

/-- Periodic saturation of the interior. -/
def cell (s : Set (X d)) : Set (X d) := orbit (interior s)

/-- Test function on the torus. -/
def Test (f : X d → ℂ) : Prop := Per f ∧ ContDiff ℝ ∞ f

/-- Raw distribution (polynomial growth imposed separately by `Slow`). -/
abbrev D (d : ℕ) := Z d → ℂ

/-- Power growth bound on the coefficients (not the distributional order
based on derivatives of test functions). -/
def HasOrder (u : D d) (m : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖u k‖ ≤ C * wt k ^ m

/-- At most polynomial growth. -/
def Slow (u : D d) : Prop := ∃ m, HasOrder u m

/-- Rapid decay. -/
def Fast (u : D d) : Prop := ∀ m, HasOrder u m

/-- Fourier coefficients (normalized). For nonperiodic input only the
restriction to `cube` matters. -/
def fc (f : X d → ℂ) : D d := fun k => ∫ x, wave (-lat k) x * f x ∂μ d

/-- Synthesis by Fourier series (intended for summable coefficients). -/
def syn (u : D d) (x : X d) : ℂ := ∑' k, wave (lat k) x * u k

def fcr (f : X d → ℝ) : D d := fc (fun x => (f x : ℂ))

def synr (u : D d) (x : X d) : ℝ := (syn u x).re

/-- Distributional derivative. -/
def dp (i : Fin d) (u : D d) : D d := fun k => Complex.I * k i * u k

/-- Convolution on coefficients, used for physical-space products
(with absolute convergence and growth bounds imposed separately).
Conversely, use ordinary pointwise multiplication of coefficients
for physical-space convolution with normalized volume. -/
def mulD (u v : D d) : D d := fun k => ∑' l, u l * v (k - l)

/-- Reality involution on distributions. -/
def conjD (u : D d) : D d := fun k => conj (u (-k))

/-- Pairing, bilinear when restricted to e.g. `Slow` times `Fast`. -/
def pair (u v : D d) : ℂ := ∑' k, u k * v (-k)

/-- Distributions agree in the interior of `s`. -/
def EqIn (u v : D d) (s : Set (X d)) : Prop :=
  ∀ f, Test f → tsupport f ⊆ cell s → pair u (fc f) = pair v (fc f)

lemma lat_neg (k : Z d) : lat (-k) = -lat k := by
  funext i; exact Int.cast_neg _

lemma brR_neg (r : ℝ) (x : X d) : brR r (-x) = brR r x := by
  simp [brR]

lemma br_neg (x : X d) : br (-x) = br x := brR_neg 1 x

lemma wt_neg (k : Z d) : wt (-k) = wt k := by
  rw [wt, lat_neg, br_neg]; rfl

lemma one_le_br (x : X d) : 1 ≤ br x := by
  unfold br brR
  rw [Real.one_le_sqrt, one_pow]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

lemma one_le_wt (k : Z d) : 1 ≤ wt k := one_le_br _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
