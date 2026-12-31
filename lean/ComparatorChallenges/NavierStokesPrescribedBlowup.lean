module

public import Mathlib

-- Match the instances selected by the solution's narrower Mathlib imports.
attribute [-instance] CompleteLattice.toCompletePartialOrder
  instCommCStarAlgebraComplex LocallyConvexSpace.toPolynormableSpace

/-!
# Prescribing first singularities across viscosities and amplitudes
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

def StrongBreakdown (ν C : ℝ) (a : H3) (e : Event) : Prop :=
  ∃ f : BoundedVelocity, SameVelocity a f ∧
    ∃ v u, IsMaximalEvolution ν f e.1 v u ∧
      HasStrongTrajectory a e.1 v ∧ IsFirstSingularity C u e

def GlobalStrongSolution (ν : ℝ) (a : H3) : Prop :=
  ∃ f : BoundedVelocity, SameVelocity a f ∧
    ∃ v u, IsMaximalEvolution ν f ⊤ v u ∧ HasStrongTrajectory a ⊤ v

def h3Ball (a : H3) (r : ℝ) : Set H3 :=
  {f | DivergenceFree f.1 ∧ dist f a < r}

/-- Vanishing vector moments through total degree N. -/
def VanishingMoments (N : ℕ) (a : Space → Space) : Prop :=
  ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ N →
    Integrable (fun x => (∏ i, x i ^ α i) • a x) ∧
    (∫ x, (∏ i, x i ^ α i) • a x) = 0

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

open _root_.MeasureTheory
open scoped FourierTransform ENNReal ContDiff lp

/-- A smooth resolution of the identity off the frequency origin.
The annulus may have arbitrary positive inner and finite outer radius. -/
structure DyadicPartition (d : ℕ) where
  symbol : EuclideanSpace ℝ (Fin d) → ℂ
  smooth : ContDiff ℝ ∞ symbol
  annular : ∃ a b : ℝ, 0 < a ∧ ∀ ξ, symbol ξ ≠ 0 → a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b
  partition : ∀ ξ, ξ ≠ 0 → HasSum (fun j : ℤ => symbol ((2 ^ (-j) : ℝ) • ξ)) 1

namespace DyadicPartition

variable {d m : ℕ} (χ : DyadicPartition d)

/-- A nonnegative sequence b which bounds the frequency bands by rank.
For example, b 0 bounds the weighted block at every frequency and point. -/
structure IsBesovLorentzMajorant (h : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (b : ℕ → ℝ) (β : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ b n
  size_lt :
    let weighted := fun n : ℕ => (n + 1 : ℝ) ^ ((1 : ℝ) / 2 - h.toReal⁻¹) * b n
    ∃ hb : Memℓp weighted h, ‖(⟨_, hb⟩ : lp (fun _ : ℕ => ℝ) h)‖ < β
  majorizes : ∀ n (s : Finset ℤ), n < s.card → ∃ j ∈ s, ∀ x,
    let block := ∫ y, (𝓕⁻ χ.symbol) y •
      WithLp.toLp 2 (fun i => (f (x - (2 ^ (-j) : ℝ) • y) i : ℂ))
    (2 ^ (-j) : ℝ) * ‖block‖ ≤ b n

/-- A strict bound on the order −1 Besov–Lorentz quasinorm, stated in
pointwise form so it also entails finiteness. -/
def HasBesovLorentzBound (h : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (β : ℝ) : Prop :=
  ∃ b, χ.IsBesovLorentzMajorant h f b β

end DyadicPartition

end

end OAI.Analysis.Fourier

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

@[expose] public noncomputable section

open Set _root_.MeasureTheory Analysis.Fourier
open scoped ContDiff ENNReal

/-- Prescribe the first singular time and site across K, with global evolution across G.
At the center, both the values on F and the finite list of linear observations agree
exactly with the target. The Hölder estimate uses the uniform norm on initial data. -/
theorem prescribe_first_singularities_holder
    {K : Set ℝ} [CompactSpace K] (hne : K.Nonempty) (hpos : K ⊆ Ioi 0)
    (F : Finset K) (target : C(K, Event)) (ht : ∀ ν, 0 < (target ν).1)
    {G : Set ℝ} (hG : IsClosed G) (haway : ∃ g > 0, G ⊆ Ici g) (hd : Disjoint G K)
    {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) (χ : DyadicPartition 3) (h : ℝ≥0∞) (hh : 2 < h) (β : ℝ) (hβ : 0 < β)
    (m : ℕ) (L : C(K, Event) →L[ℝ] (Fin m → ℝ)) :
    ∃ (a : Space → Space) (a₃ : H3), ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      DivergenceFree a ∧ VanishingMoments N a ∧ a₃.1 =ᵐ[volume] a ∧
      ∃ r > 0, ∃ event : H3 → C(K, Event),
        (∀ f ∈ h3Ball a₃ r, χ.HasBesovLorentzBound h f.1 β) ∧
        (∃ M > (0 : ℝ), ∃ γ ∈ Ioc (0 : ℝ) 1,
          ∀ f ∈ h3Ball a₃ r, ∀ g ∈ h3Ball a₃ r, ∀ ν μ : K,
            |(event f ν).1 - (event g μ).1| + ‖(event f ν).2 - (event g μ).2‖ ^ 2 ≤
              M * ((eLpNorm (fun x => f.1 x - g.1 x) ⊤ volume).toReal +
                |ν.val - μ.val|) ^ γ) ∧
        ContinuousOn (fun x : H3 × K => event x.1 x.2) (h3Ball a₃ r ×ˢ univ) ∧
        (∃ C > 0, ∀ f ∈ h3Ball a₃ r, ∀ ν : K, StrongBreakdown ν C f (event f ν)) ∧
        (∀ f ∈ h3Ball a₃ r, ∀ ν : K,
          Real.sqrt |(event f ν).1 - (target ν).1| + ‖(event f ν).2 - (target ν).2‖ < ε) ∧
        (∀ ν ∈ F, event a₃ ν = target ν) ∧ L (event a₃) = L target ∧
        (∀ f ∈ h3Ball a₃ r, ∀ ν ∈ G, GlobalStrongSolution ν f) := by
  sorry

/-- A single ray through a nonzero test field hits the prescribed singular
events at the amplitudes in B. Breakdown at those amplitudes and global
existence at the amplitudes in G persist throughout a neighborhood of
the test field. Both assertions concern the unforced equation at viscosity one. -/
theorem alternate_on_ray
    (B G : Set ℝ) (hB : B.Finite) (hG : G.Finite)
    (hp : B ⊆ Ioi 0) (hp' : G ⊆ Ioi 0) (hd : Disjoint G B)
    (target : B → Event) (ht : ∀ α, 0 < (target α).1) :
    ∃ (a : Space → Space) (a₃ : H3), a₃.1 ≠ 0 ∧
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ DivergenceFree a ∧ a₃.1 =ᵐ[volume] a ∧
      ∃ r > 0, ∃ C > 0,
        (∀ α : B,
          ∃ u : H3, u.1 = α.val • a₃.1 ∧ StrongBreakdown 1 C u (target α)) ∧
        (∀ f ∈ h3Ball a₃ r, ∀ α ∈ B,
          ∃ u : H3, u.1 = α • f.1 ∧ ∃ e, StrongBreakdown 1 C u e) ∧
        (∀ f ∈ h3Ball a₃ r, ∀ α ∈ G,
          ∃ u : H3, u.1 = α • f.1 ∧ GlobalStrongSolution 1 u) := by
  sorry

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
