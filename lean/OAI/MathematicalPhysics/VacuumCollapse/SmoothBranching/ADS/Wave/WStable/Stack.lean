module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Horizontal conditions in the primary design

Interfaces to the construction of the primary geometry in the reflecting argument.
There are two rather different types of horizontal condition:

* In the static primary calculation we need certain *nonzero* determinants.
  This is a countable condition which we can impose using a common shift.
* To establish the gap in the dynamical calculation we also need tests
  that follow already from using well-separated stacks and a particular
  inner configuration.

`Horizontal.ok` captures the combination of the two. At this interface
it can remain abstract. Record

* the static consequence needed in solving the membrane equations, and
* sufficient stack criteria.

Cf. ADS §H (horizontal motions in stability; static response; choice of
the primary). All here for **raw** masses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra WGeo

namespace HorizontalTest

/-- Negative-phase Fourier coefficient of the log-sine kernel centered at
a phase (here `w` is exp(−i·center)). -/
def coeff (w : ℂ) (k : ℤ) : ℂ :=
  (- (2 * |(k : ℝ)|)⁻¹ : ℝ) * w ^ k

/-- As `coeff`, including a factor 1−cos. -/
def hit (w : ℂ) (k : ℤ) : ℂ :=
  coeff w k - (coeff w (k-1) + coeff w (k+1)) / 2

/-- Root at twice the argument of r+it, giving w for the Fourier coefficient. -/
def center (t r : ℝ) : ℂ :=
  (r - Complex.I * t)^2 / ((r^2+t^2 : ℝ) : ℂ)

def coupling (t r : ℝ) (k : ℤ) : ℂ :=
  hit (-1) k - hit (center t r) k

/-- Leading majority static matrix after eliminating the frequency variable. -/
def matrix {n : ℕ} (p : Pattern n) (k : ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    ((if i = j then p.R i * p.wind i else 0 : ℝ) : ℂ) +
      2 * p.m j * coupling (p.T i - p.T j) (p.R i + p.R j) k

def StaticClear {n : ℕ} (p : Pattern n) : Prop :=
  ∀ k : ℤ, Even k → 2 ≤ |k| → (matrix p k).det ≠ 0

end HorizontalTest

open HorizontalTest

class HorizontalTheory [Horizontal] : Prop where
  static {n : ℕ} (p : Pattern n) : Horizontal.ok p → StaticClear p

/-- Sufficient stack asymptotics for horizontal stability. -/
structure StackLike {n : ℕ} (p : Hy (Pattern n)) (D : Hy ℝ) (i j : Fin n) (m : ℝ) : Prop where
  grow : Near Filter.atTop D
  shape : Ev p.Shape
  ne : i ≠ j
  mass : 2.35 ≤ m ∧ m ≤ 2.36
  r1 : p.R i - 1 ≺ 1
  r2 : p.R j - 2 ≺ 1
  gap : (p.T j - p.T i) - 3 ≺ 1
  m1 : p.m i - 1 ≺ 1
  m2 : p.m j - m ≺ 1
  lock1 : Ev (p.lock i / p.m i ≤ 0.22)
  lock2 : Ev (p.lock j / p.m j ≤ 0.41)
  locks (k) : p.lock k ≲ p.m k
  scale (k) : p.R k ≐ p.m k
  upper (k) : p.R k ≲ D ^ n
  outer (k) : k ≠ i → k ≠ j → D ≲ p.R k
  separate (k l) : k ≠ i → k ≠ j → k ≠ l →
    (D * p.R k ≲ p.R l) ∨ (D * p.R l ≲ p.R k)
  error (k l) : k ≠ l →
    D * (|p.T k - p.T l| / (p.R k + p.R l) - 1) ≲ 1

class StackHoriz [Horizontal] : Prop where
  shifts {n : ℕ} (p : Pattern n) : (∀ i, 0 < p.R i) → (∀ i, 0 < p.m i) →
    Set.Countable {s | ¬ StaticClear (p.shift s)}
  stack_ok {n : ℕ} (p : Hy (Pattern n)) (D : Hy ℝ) (i j : Fin n) (m : ℝ) :
    StackLike p D i j m → Ev (StaticClear p → Horizontal.ok p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
