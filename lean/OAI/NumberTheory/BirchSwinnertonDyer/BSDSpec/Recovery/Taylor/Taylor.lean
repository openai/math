module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor

open Filter MeasureTheory
open scoped ENNReal Topology

/-- Germ z Q(z) at zero, value filled by the residue there. -/
def filled (T : Target) (z : ℂ) : ℂ :=
  if z = 0 then T.m 0 else z * T.Q z

/-- Central logarithmic coefficient c_A(n) (n > 0):
n times this is the coefficient of degree n−1 of Q at zero. -/
def c (T : Target) (n : ℕ) : ℂ :=
  iteratedDeriv n (filled T) 0 / n.factorial / n

/-- Root limsup along samples on a set of indices. -/
def rate (T U : Target) (sample : ℕ → ℕ) (indices : Set ℕ) : ℝ≥0∞ :=
  limsup (fun j =>
    ENNReal.ofReal (‖c T (sample j) - c U (sample j)‖ ^ (sample j : ℝ)⁻¹))
    (atTop ⊓ 𝓟 indices)

/-- Distance to the nearest noncentral pole of Q_A − Q_B. -/
def radius (T U : Target) : ℝ≥0∞ :=
  ⨅ (z : ℂ) (_ : z ≠ 0) (_ : T.m z ≠ U.m z), ‖z‖ₑ

/-- Positive upper Banach density. -/
def Thick (J : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ l : ℕ in atTop,
    ∃ u : ℕ, δ * l < (J ∩ Set.Ioc u (u+l)).ncard

/-- Thick classes modulo m. -/
def classes (J : Set ℕ) (m : ℕ) : Set (ZMod m) :=
  {a | Thick (J ∩ {n : ℕ | (n : ZMod m) = a})}

/-- Enlarge by allowing negatives; all unit multiples if `rat`. -/
def enlarge (rat : Prop) {m : ℕ} (A : Set (ZMod m)) : Set (ZMod m) :=
  {a | a ∈ A ∨ -a ∈ A ∨ (rat ∧ ∃ b ∈ A, ∃ u : (ZMod m)ˣ, a = (u : ZMod m) * b)}

/-- The proportion after enlargement is at least b along cofinal moduli. -/
def Wide (rat : Prop) (J : Set ℕ) (b : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ m : ℕ, 0 < m ∧ d ∣ m ∧
    b * m ≤ (enlarge rat (classes J m)).ncard

def innerRadius (b : ℝ) : ℝ := 1 / (2 * Real.sin (Real.pi * (b - 1/2)))

def Left (T U : Target) : Prop := ∀ z, T.m z ≠ U.m z → z.re ≤ 0

/-- One random degree per interval [start, start + width] of naturals:
use independent uniforms on 0,…,width and add start. -/
def draws (width : ℕ → ℕ) : Measure ((j : ℕ) → Fin (width j + 1)) :=
  Measure.infinitePi fun j => (PMF.uniformOfFintype (Fin (width j + 1))).toMeasure

/-- Natural density zero. -/
def Sparse (S : Set ℕ) : Prop :=
  Tendsto (fun k : ℕ => ((S ∩ Set.Iio k).ncard : ℝ) / k) atTop (𝓝 0)

structure Results : Prop where
  filled_analytic (T : Target) : AnalyticAt ℂ (filled T) 0
  intrinsic (T U : Target) : T.A.Isogenous U.A → c T = c U

  /-- Recovery from Taylor coefficients, including the deletion clause. -/
  recovery (T U : Target) (rat : Prop) (J S : Set ℕ) (b : ℝ) (R : ℝ≥0∞) :
    (rat → ∀ z, ∃ q : ℚ, T.m z - U.m z = q) →
    Wide rat J b → 1/2 < b → b ≤ 1 → ¬ Thick S →
    rate T U id (J \ S) ≤ R⁻¹ →
    (∀ z : ℂ, z ≠ 0 → ‖z‖ₑ < R →
      (innerRadius b < ‖z‖ ∨ b = 1 ∨ Left T U) → T.m z = U.m z) ∧
    (R = ⊤ → T.A.Isogenous U.A)

  /-- Computing a bound using periodic samples. -/
  periodic (rat : Prop) (J : Set ℕ) (d : ℕ) (A : Set (ZMod d)) :
    0 < d → (∀ᶠ n : ℕ in atTop, (n : ZMod d) ∈ A → n ∈ J) →
    Wide rat J ((enlarge rat A).ncard / (d : ℝ))

  distance (T U : Target) :
    0 < radius T U ∧ (radius T U = ⊤ ↔ T.A.Isogenous U.A)

  /-- One random coefficient per interval. -/
  random (start width : ℕ → ℕ) :
    Tendsto start atTop atTop → Tendsto width atTop atTop →
    ∀ᵐ i ∂draws width, ∀ (T U : Target) (S : Set ℕ), Sparse S →
      rate T U (fun j => start j + (i j : ℕ)) Sᶜ = (radius T U)⁻¹

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor
