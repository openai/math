module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# The limiting radial problem

Data and estimates used for the transverse state and the two exclusions.
See ADS, `ttorus`, subsections 3–5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open scoped ContDiff

abbrev Scalar := ℝ → ℝ

def Bound (n : ℕ) (f : Scalar) (C : ℝ) : Prop :=
  ∀ j ≤ n, ∀ x, |iteratedDeriv j f x| * (1 + |x|)^n ≤ C

structure Rapid (f : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ f
  bounds (n : ℕ) : ∃ C, Bound n f C

/-- Partner log-interaction on the limiting radial width. -/
def well (f : Scalar) (x : ℝ) : ℝ := ∫ y, max x y * f y

abbrev Profile := Hand → Scalar

structure Level where
  f : Profile
  E : Hand → ℝ

section
variable [Spec]
open Spec

def wall (l : Level) (i : Hand) (x : ℝ) : ℝ :=
  well ((l.f i.rev)^2) x - a i * x - l.E i

def op (l : Level) (i : Hand) (k : ℕ) (z : Scalar) (x : ℝ) : ℝ :=
  -(deriv (deriv z) x) / (2 * (k * q i)^2) + wall l i x * z x

def bare (i : Hand) (z : Scalar) (x : ℝ) : ℝ :=
  -(deriv (deriv z) x) / (2 * (q i)^2) - a i * x * z x

structure State (l : Level) : Prop where
  rapid (i : Hand) : Rapid (l.f i)
  mass (i : Hand) : (∫ x, l.f i x ^ 2) = 1
  op_zero (i : Hand) : op l i 1 (l.f i) = 0
  wall_d (i : Hand) (x : ℝ) :
    HasDerivAt (wall l i) ((∫ y in Set.Iic x, l.f i.rev y ^ 2) - a i) x
  wall_dd (i : Hand) (x : ℝ) :
    HasDerivAt (deriv (wall l i)) (l.f i.rev x ^ 2) x
  positive (i : Hand) (x : ℝ) : 0 < l.f i x
  action (i : Hand) :
    Irrational (q i / Real.pi * ∫ x, Real.sqrt (-2 * wall l i x))
  translate (i : Hand) :
    (∫ x, deriv (l.f i) x * (x * l.f i x)) = -(1/2)
  virial (i : Hand) :
    (∫ x, deriv (l.f i) x * bare i (l.f i) x) = a i / 2

/-- Scalar inversion, including all pure multiples. Using total
linear maps (off-domain values are irrelevant). -/
def Single (l : Level) : Prop :=
  ∀ (i : Hand) (k : ℕ), 1 ≤ k →
  ∃ L : Scalar →ₗ[ℝ] Scalar,
    (∀ g : Scalar, Rapid g →
      Rapid (L g) ∧
      ∀ x, op l i k (L g) x =
        g x - if k = 1 then (∫ y, l.f i y * g y) * l.f i x else 0) ∧
    ∀ n, ∃ m C, ∀ g M, Rapid g → Bound m g M → Bound n (L g) (C * M)

abbrev ScalarPair := Hand → ℝ

/-- Inversion at the radial pair. The rightmost column comes from
varying the prefactor on the kinetic term, i.e. a common dilation. -/
structure Response (l : Level) (g : Profile) (μ : ScalarPair)
    (z : Profile) (χ : ScalarPair) (d : ℝ) : Prop where
  rapid (i : Hand) : Rapid (z i)
  norm_eq (i : Hand) : 2 * (∫ x, l.f i x * z i x) = μ i
  solve (i : Hand) (x : ℝ) :
    op l i 1 (z i) x +
      (2 * well (l.f i.rev * z i.rev) x - χ i) * l.f i x +
      d * bare i (l.f i) x = g i x
  projection :
    2 * (∑ i, ∫ x, deriv (l.f i) x * g i x) =
      (∑ i, (a i - 1) * μ i) + d

def Pair (l : Level) : Prop :=
  ∃ L : (Profile × ScalarPair) →ₗ[ℝ] (Profile × ScalarPair × ℝ),
    (∀ g μ, (∀ i, Rapid (g i)) →
      let z := L (g, μ)
      Response l g μ z.1 z.2.1 z.2.2) ∧
    ∀ n, ∃ m C, ∀ g μ M, (∀ i, Rapid (g i)) →
      (∀ i, Bound m (g i) M) →
      (∀ i, |μ i| ≤ M) →
      let z := L (g, μ)
      (∀ i, Bound n (z.1 i) (C * M)) ∧
      (∀ i, |z.2.1 i| ≤ C * M) ∧ |z.2.2| ≤ C * M

def Ratio [Ridge] : Prop :=
  ∀ j, Irrational ((q 0 / Real.sqrt (Ridge.power 0 j 0)) /
    (q 1 / Real.sqrt (Ridge.power 0 j 1)))

end

/-- The standard parameter choice together with radial solutions. -/
class Seed [Ridge] where
  spec : Spec
  ratio : @Ratio spec _
  level : Level
  state : @State spec level
  single : @Single spec level
  pair : @Pair spec level

abbrev seedSpec [Ridge] [Seed] : Spec := Seed.spec

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Radii.seedSpec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii
