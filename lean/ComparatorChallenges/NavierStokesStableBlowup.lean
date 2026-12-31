module

public import Mathlib

-- Match the instances selected by the solution's narrower Mathlib imports.
attribute [-instance] instCommCStarAlgebraComplex LocallyConvexSpace.toPolynormableSpace

/-!
# Stable first singularities for unforced Navier–Stokes on ℝ³
-/

namespace OAI.Analysis.Fourier.RealSobolev

@[expose] public noncomputable section
open MeasureTheory
open scoped FourierTransform Real

variable (d m : ℕ)

/-- Include a real vector into complex Euclidean space coordinatewise. -/
def complexify : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (RCLike.ofRealCLM (K := ℂ)).comp
      ((EuclideanSpace.proj i).restrictScalars ℝ))

/-- Physical L² classes on d-space with m real components. -/
abbrev Field := Lp (EuclideanSpace ℝ (Fin m)) 2
  (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The weight on the transform is (1 + |2πξ|²)^(k/2). -/
def weighted (k : ℕ) (f : Field d m) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin m) :=
  Real.sqrt (1 + (2 * π * ‖ξ‖) ^ 2) ^ k •
    𝓕 ((complexify m).compLpL 2 volume f) ξ

/-- The inhomogeneous real Sobolev space. -/
def Space (k : ℕ) := {f : Field d m // MemLp (weighted d m k f) 2 volume}

/-- The weighted transform as an L² class. -/
def coefficients {k : ℕ} (f : Space d m k) :
    Lp (EuclideanSpace ℂ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  f.2.toLp (weighted d m k f.1)

instance {k : ℕ} : PseudoMetricSpace (Space d m k) :=
  PseudoMetricSpace.induced (coefficients d m) inferInstance

end

end OAI.Analysis.Fourier.RealSobolev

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

public section

open Set MeasureTheory
open scoped ContDiff

/-- Full solenoidal balls in H³, L∞ and L³ with a common smooth center.
The singular event is Hölder continuous on each ball, in uniform
distance on the first two and in L³ distance on the third. -/
theorem stable_first_singularities (ν : ℝ) (hν : 0 < ν) (N : ℕ) :
    ∃ (a : Space → Space) (a₃ : H3) (aSup : BoundedVelocity) (aCrit : CriticalVelocity),
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ DivergenceFree a ∧
      VanishingMoments N a ∧ a₃.1 =ᵐ[volume] a ∧ aSup =ᵐ[volume] a ∧ aCrit =ᵐ[volume] a ∧
      ∃ C > (0 : ℝ),
        (∃ r > 0, ∃ event : H3 → Event, (∀ f ∈ h3Ball a₃ r, StrongBreakdown ν C f (event f)) ∧
          ∃ α > (0 : ℝ), ∃ L > 0, ∀ f ∈ h3Ball a₃ r, ∀ g ∈ h3Ball a₃ r,
            dist (event f) (event g) ≤
              L * (eLpNorm (fun x => f.1 x - g.1 x) ⊤ volume).toReal ^ α) ∧
        (∃ r > 0, ∃ event : BoundedVelocity → Event,
          (∀ f ∈ supBall aSup r, MildBreakdown ν C f (event f)) ∧
          ∃ α > (0 : ℝ), ∃ L > 0, ∀ f ∈ supBall aSup r, ∀ g ∈ supBall aSup r,
            dist (event f) (event g) ≤ L * dist f g ^ α) ∧
        ∃ C' > (0 : ℝ), ∃ r > 0, ∃ event : CriticalVelocity → Event,
          (∀ f ∈ criticalBall aCrit r, CriticalBreakdown ν C' f (event f)) ∧
          ∃ α > (0 : ℝ), ∃ L > 0, ∀ f ∈ criticalBall aCrit r, ∀ g ∈ criticalBall aCrit r,
            dist (event f) (event g) ≤ L * dist f g ^ α := by
  sorry

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
