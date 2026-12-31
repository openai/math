module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import OAI.Analysis.Fourier.RealSobolev.Definition

/-!
# Unforced evolution on the whole of three-dimensional space

The kernel equation makes sense for arbitrary solenoidal L∞ data. In
particular it imposes no norm continuity at time zero. A strong H³
trajectory uses the Fourier metric up to and including its initial time.
Both trajectories are represented by a classical velocity at positive times.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Laplacian ContDiff Real

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev BoundedVelocity := Lp Space ⊤ (volume : Measure Space)

/-- The inhomogeneous L² Sobolev space of velocity fields of order k. -/
abbrev SobolevVelocity (k : ℕ) := Analysis.Fourier.RealSobolev.Space 3 3 k
abbrev H3 := SobolevVelocity 3

/-- Pairing with gradients of compactly supported smooth scalar tests. -/
structure DivergenceFree (a : Space → Space) : Prop where
  locallyIntegrable : LocallyIntegrable a volume
  tests : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, inner ℝ (a x) (gradient φ x)) = 0

/-- For positive diffusion time the integral of this Gaussian is one. -/
def gaussian (τ : ℝ) (x : Space) : ℝ :=
  (Real.sqrt (4 * π * τ))⁻¹ ^ 3 * Real.exp (-‖x‖ ^ 2 / (4 * τ))

def spatialDerivative (i : Fin 3) (g : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- The k-th derivative of the ij-th entry of the Oseen tensor. The
half-line integral accounts for the gradient part of the projection. -/
def oseenDerivative (τ : ℝ) (i j k : Fin 3) (x : Space) : ℝ :=
  (if i = j then spatialDerivative k (gaussian τ) x else 0) +
    ∫ s : ℝ in Ioi 0, spatialDerivative i
      (spatialDerivative j (spatialDerivative k (gaussian (τ + s)))) x

/-- Velocity tensored with itself and acted on by the differentiated kernel. -/
def quadraticConvolution (τ : ℝ) (v : Space → Space) (x : Space) : Space :=
  ∫ y, ∑ i, ∑ j, ∑ k,
    (oseenDerivative τ i j k y * v (x - y) j * v (x - y) k) •
      EuclideanSpace.single i 1

/-- The spatial convolution in the Duhamel integral. -/
def quadraticTerm (ν : ℝ) (v : ℝ → BoundedVelocity) (t : ℝ) (x : Space) (s : ℝ) : Space :=
  quadraticConvolution (ν * (t - s)) (v s) x

/-- Bounded mild solution on the closed interval from 0 to b. -/
structure IsBoundedMildSolution (ν : ℝ) (f : BoundedVelocity) (b : ℝ)
    (v : ℝ → BoundedVelocity) : Prop where
  initial : v 0 = f
  bounded : ∃ M : ℝ, ∀ t ∈ Icc 0 b, ‖v t‖ ≤ M
  duhamel : ∀ t ∈ Ioc 0 b, ∀ᵐ x ∂volume,
    IntegrableOn (quadraticTerm ν v t x) (Ioo 0 t) ∧
    v t x = (∫ y, gaussian (ν * t) y • f (x - y)) -
      ∫ s in Ioo 0 t, quadraticTerm ν v t x s

/-- The unforced PDE in intrinsic operators, at a positive time. -/
structure SolvesClassicallyAt (ν : ℝ) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ)
    (t : ℝ) : Prop where
  velocity (x : Space) : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)
  pressure (x : Space) : ContDiffAt ℝ ∞ (Function.uncurry p) (t, x)
  divergence (x : Space) : LinearMap.trace ℝ Space (fderiv ℝ (u t) x).toLinearMap = 0
  equation (x : Space) : HasDerivAt (fun s => u s x)
    (ν • Δ (u t) x - fderiv ℝ (u t) x (u t x) - gradient (p t) x) t

/-- T is the maximal lifespan. Every bounded mild solution is a restriction
of v. For positive times u is its smooth representative. -/
structure IsMaximalEvolution (ν : ℝ) (f : BoundedVelocity) (T : EReal)
    (v : ℝ → BoundedVelocity) (u : ℝ → Space → Space) : Prop where
  positive : 0 < T
  solves : ∀ b : ℝ, 0 ≤ b → b < T → IsBoundedMildSolution ν f b v
  maximal : ∀ b : ℝ, 0 ≤ b → ∀ w, IsBoundedMildSolution ν f b w →
    b < T ∧ EqOn w v (Icc 0 b)
  represents : ∀ t : ℝ, 0 < t → t < T → u t =ᵐ[volume] v t
  classical : ∃ p, ∀ t : ℝ, 0 < t → t < T → SolvesClassicallyAt ν u p t

/-- The Sobolev and bounded representatives agree almost everywhere. -/
def SameVelocity {k : ℕ} (a : SobolevVelocity k) (f : BoundedVelocity) : Prop :=
  a.1 =ᵐ[volume] f

/-- The mild trajectory is continuous with values in H³ up to its initial time. -/
def HasStrongTrajectory (a : H3) (T : EReal) (v : ℝ → BoundedVelocity) : Prop :=
  ∃ w : ℝ → H3, w 0 = a ∧
    (∀ b : ℝ, b < T → ContinuousOn w (Icc 0 b)) ∧
    ∀ t : ℝ, 0 ≤ t → t < T → SameVelocity (w t) (v t)

/-- At time b the classical evolution from a is regular and has value y.
The time in the kernel and the time in the Hᵏ trajectory are the same. -/
def Reaches {k : ℕ} (ν b : ℝ) (a y : SobolevVelocity k) : Prop :=
  ∃ (f : BoundedVelocity) (T : EReal), ∃ v u,
    b < T ∧ SameVelocity a f ∧ IsMaximalEvolution ν f T v u ∧
    ∃ w : ℝ → SobolevVelocity k, ContinuousOn w (Icc 0 b) ∧ w 0 = a ∧ w b = y ∧
      ∀ t ∈ Icc 0 b, SameVelocity (w t) (v t)

end

/-!
# Open sets of first singularities

A singular site is detected by the speed in every backward spacetime
neighborhood. The same constant C bounds the time from above and away
from zero, the site, and the spatially localized Type I envelope.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ContDiff

abbrev Event := ℝ × Space

def IsSingularSite (u : ℝ → Space → Space) (T : ℝ) (z : Space) : Prop :=
  ∀ r > (0 : ℝ), ∀ B : ℝ, ∃ t ∈ Ioo 0 T, T - t < r ∧
    ∃ x, ‖x - z‖ < r ∧ B < ‖u t x‖

structure IsFirstSingularity (C : ℝ) (u : ℝ → Space → Space) (e : Event) : Prop where
  time : e.1 ∈ Icc C⁻¹ C
  site : ‖e.2‖ ≤ C
  unique : ∀ x, IsSingularSite u e.1 x ↔ x = e.2
  speed : ∀ t ∈ Ioo 0 e.1, ∀ x, ‖u t x‖ ≤
    C * (1 + 1 / (Real.sqrt (e.1 - t) + ‖x - e.2‖))

def MildBreakdown (ν C : ℝ) (a : BoundedVelocity) (e : Event) : Prop :=
  ∃ v u, IsMaximalEvolution ν a e.1 v u ∧ IsFirstSingularity C u e

def StrongBreakdown (ν C : ℝ) (a : H3) (e : Event) : Prop :=
  ∃ f : BoundedVelocity, SameVelocity a f ∧
    ∃ v u, IsMaximalEvolution ν f e.1 v u ∧
      HasStrongTrajectory a e.1 v ∧ IsFirstSingularity C u e

def GlobalStrongSolution (ν : ℝ) (a : H3) : Prop :=
  ∃ f : BoundedVelocity, SameVelocity a f ∧
    ∃ v u, IsMaximalEvolution ν f ⊤ v u ∧ HasStrongTrajectory a ⊤ v

def h3Ball (a : H3) (r : ℝ) : Set H3 :=
  {f | DivergenceFree f.1 ∧ dist f a < r}

def supBall (a : BoundedVelocity) (r : ℝ) : Set BoundedVelocity :=
  {f | DivergenceFree f ∧ dist f a < r}

/-- Vanishing vector moments through total degree N. -/
def VanishingMoments (N : ℕ) (a : Space → Space) : Prop :=
  ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ N →
    Integrable (fun x => (∏ i, x i ^ α i) • a x) ∧
    (∫ x, (∏ i, x i ^ α i) • a x) = 0

end

/-!
# Evolution from critical L³ data

In Kato's class the path is continuous in L⁶ at positive times, with
t^{1/4} times its norm tending to zero at the initial time. We state
the equation using explicit L⁶ representatives for the heat flow and
Oseen convolution, so membership in L⁶ and convergence of the time
integral are part of the assertion.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

scoped instance fact_one_le_three : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
scoped instance fact_one_le_six : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev CriticalVelocity := Lp Space 3 (volume (α := Space))
abbrev RegularizedVelocity := Lp Space 6 (volume (α := Space))

structure IsCriticalMildSolution (ν : ℝ) (a : CriticalVelocity) (b : ℝ)
    (v : ℝ → RegularizedVelocity) : Prop where
  continuous : ContinuousOn v (Ioc 0 b)
  initial : Tendsto (fun t : ℝ => t ^ (1/4 : ℝ) * ‖v t‖) (𝓝[Ioc 0 b] 0) (𝓝 0)
  duhamel : ∀ t ∈ Ioc 0 b, ∃ (free : RegularizedVelocity) (source : ℝ → RegularizedVelocity),
    (free =ᵐ[volume] fun x => ∫ y, gaussian (ν * t) y • a (x - y)) ∧
    (∀ s ∈ Ioo 0 t, source s =ᵐ[volume] quadraticConvolution (ν * (t - s)) (v s)) ∧
    IntervalIntegrable source volume 0 t ∧ v t = free - ∫ s in 0..t, source s

structure IsMaximalCriticalEvolution (ν : ℝ) (a : CriticalVelocity) (T : EReal)
    (v : ℝ → RegularizedVelocity) (u : ℝ → Space → Space) : Prop where
  positive : 0 < T
  solves : ∀ b : ℝ, b < T → IsCriticalMildSolution ν a b v
  maximal : ∀ b : ℝ, ∀ w, IsCriticalMildSolution ν a b w → b < T ∧ EqOn w v (Ioc 0 b)
  represents : ∀ t : ℝ, 0 < t → t < T → u t =ᵐ[volume] v t
  classical : ∃ p, ∀ t : ℝ, 0 < t → t < T → SolvesClassicallyAt ν u p t
  trajectory : ∃ w : ℝ → CriticalVelocity, w 0 = a ∧
    (∀ b : ℝ, b < T → ContinuousOn w (Icc 0 b)) ∧
    ∀ t : ℝ, 0 < t → t < T → w t =ᵐ[volume] v t

/-- A unique first singular site with the speed bound for critical
initial data. The last summand allows unbounded data at time zero. -/
def CriticalBreakdown (ν C : ℝ) (a : CriticalVelocity) (e : Event) : Prop :=
  ∃ v u, IsMaximalCriticalEvolution ν a e.1 v u ∧ e.1 ∈ Icc C⁻¹ C ∧ ‖e.2‖ ≤ C ∧
    (∀ x, IsSingularSite u e.1 x ↔ x = e.2) ∧
    ∀ t ∈ Ioo 0 e.1, ∀ x, ‖u t x‖ ≤
      C * (1 + 1 / (Real.sqrt (e.1 - t) + ‖x - e.2‖) + 1 / Real.sqrt t)

def criticalBall (a : CriticalVelocity) (r : ℝ) : Set CriticalVelocity :=
  {f | DivergenceFree f ∧ dist f a < r}

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
