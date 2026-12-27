module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Readings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger
public import Mathlib.Probability.Distributions.Gaussian.Multivariate


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open ProbabilityTheory Abelian
open scoped RealInnerProductSpace ComplexConjugate

def multiplicity (U V : Voice) : ℕ := U.A.corner V.A U.e V.e

variable {I J : Type} [Fintype I] [Fintype J] (P : Profile) (X : I → Voice)

/-- Hom pairing d. -/
def pairing (a b : I → ℂ) : ℂ :=
  ∑ i, ∑ j, a i * conj (b j) * multiplicity (X i) (X j)

/-- Covariance matrix for the limiting Gaussian. -/
def G (a : J → I → ℂ) : Matrix J J ℝ :=
  .of fun j j' => (pairing X (a j) (a j')).re / 2

/-! ## Gaussian realization of Hom -/

def schedule (T w : ℝ) : Pitch :=
  ⟨Real.log T / Real.sqrt (w * Real.log T), w⟩

def readings (a : J → I → ℂ) (q : Pitch) (χ : ℂ → ℝ) (y : ℝ) :
    EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j =>
    Real.sqrt (2/3) * (read P q (mix X (a j)) χ (3*q.L/2) y).re

/-- W with the product tent. The schedule has D = √(w log T)
for large T (in the stated ranges). B = D makes the box depth D/L = w. -/
def W (a : J → I → ℂ) (T w : ℝ) : ℝ → EuclideanSpace ℝ J :=
  let q := schedule T w
  readings P X a q (q.tent q.D)

/-- **Gaussian realization of Hom.**

Stated along all sequences of heights tending to infinity.
Additionally, changing the taper costs an error with a measurable
majorant of integral tending to 0. Thus convergence also holds
for any taper giving measurable readings (more generally one has
convergence of upper and lower integrals). -/
def Law [DecidableEq J] (a : J → I → ℂ) : Prop :=
  ∀ θ ∈ Ioc (0 : ℝ) 1,
  ∀ T w : ℕ → ℝ,
  Tendsto T atTop atTop →
  (∀ᶠ n in atTop, w n ∈ Ioc 0 1) →
  Tendsto (fun n => w n * Real.log (T n)) atTop atTop →
  let μ := fun n => ordinates (T n) (T n ^ θ)
  (∀ᶠ n in atTop, (schedule (T n) (w n)).Valid) ∧
  (∀ f : EuclideanSpace ℝ J → ℝ, (∃ C, LipschitzWith C f) → (∃ C, ∀ x, |f x| ≤ C) →
    Tendsto (fun n => ∫ y, f (W P X a (T n) (w n) y) ∂μ n) atTop
      (𝓝 (∫ x, f x ∂multivariateGaussian 0 (G X a)))) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let q := schedule (T n) (w n)
    ∃ E : ℝ → ℝ,
      Measurable E ∧ Integrable E (μ n) ∧
      (∫ y, E y ∂μ n) < ε ∧
      ∀ y ∈ Icc (T n) (T n + T n ^ θ),
        ∀ χ, q.Taper q.D χ → dist (readings P X a q χ y) (W P X a (T n) (w n) y) ≤ E y

/-! ## Moment matching -/

/-- Covariance for the shifted family. -/
def S (a : J → I → ℂ) (q : Pitch) (u : J → ℝ) : Matrix J J ℝ :=
  .of fun j j' => G X a j j' * overlap P q (u j) (u j')

/-- Vector of full readings (real parts). -/
def full (a : J → I → ℂ) (q : Pitch) (u : J → ℝ) (y : ℝ) :
    EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j => (Z P q (mix X (a j)) (u j) y).re

def monomial {n : ℕ} (x : Fin n → EuclideanSpace ℝ J) (z : EuclideanSpace ℝ J) : ℝ :=
  ∏ i, ⟪x i, z⟫

/-- **Mixed moments theorem.**

Real form: complex mixed moments (allowing conjugates) follow
by expanding in real coordinates. Uniformity e.g. in the number
of shifts, and freedom to test linear forms. -/
def Mixed : Prop :=
  ∀ k : ℕ, ∀ A : ℝ,
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
  ∀ q : Pitch, q.Valid →
  ∀ T H : ℝ, Real.exp (5*(k : ℝ)*q.L) ≤ H →
  ∀ (J : Type) [Fintype J] [DecidableEq J],
  ∀ a : J → I → ℂ, (∀ j i, ‖a j i‖ ≤ A) →
  ∀ u : J → ℝ, (∀ j, u j ∈ q.range) →
  ∀ n : ℕ, n ≤ k →
  ∀ R : ℝ, 1 ≤ R →
  ∀ x : Fin n → EuclideanSpace ℝ J, (∀ i, ∑ j, |x i j| ≤ R) →
    |(∫ y, monomial x (full P X a q u y) ∂ordinates T H) -
      (∫ z, monomial x z ∂multivariateGaussian 0 (S P X a q u))| ≤
        C * R^n * Real.exp (-c*q.L)

/-! ## Theorem -/

structure Realization : Prop where
  localized (a : I → ℂ) : Localized P (mix X a)
  positive (J : Type) [Fintype J] (a : J → I → ℂ) :
    (G X a).PosSemidef
  law (J : Type) [Fintype J] [DecidableEq J] (a : J → I → ℂ) : Law P X a
  positive_shift (J : Type) [Fintype J] (a : J → I → ℂ)
    (q : Pitch) (hq : q.Valid) (u : J → ℝ) :
    (∀ j, u j ∈ q.range) → (S P X a q u).PosSemidef
  mixed : Mixed P X

structure Gaussian : Prop where
  kernels : KernelLaws
  ordinary (A B : Points ℚ) : A.IsAV → B.IsAV →
    A.corner B 1 1 = A.homDim B
  radical (I : Type) [Fintype I] (X : I → Voice) (a : I → ℂ) :
    (pairing X a a).re = 0 → mix X a = 0
  realized (P : Profile) (I : Type) [Fintype I] (X : I → Voice) : Realization P X

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
