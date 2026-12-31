module

public import Mathlib

-- Match the instances selected by the solution's narrower Mathlib imports.
attribute [-instance] instCommCStarAlgebraComplex LocallyConvexSpace.toPolynormableSpace

/-!
# Simultaneous preparation across viscosities and the sharp size threshold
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

/-- At time b the classical evolution from a is regular and has value y.
The time in the kernel and the time in the Hᵏ trajectory are the same. -/
def Reaches {k : ℕ} (ν b : ℝ) (a y : SobolevVelocity k) : Prop :=
  ∃ (f : BoundedVelocity) (T : EReal), ∃ v u,
    b < T ∧ SameVelocity a f ∧ IsMaximalEvolution ν f T v u ∧
    ∃ w : ℝ → SobolevVelocity k, ContinuousOn w (Icc 0 b) ∧ w 0 = a ∧ w b = y ∧
      ∀ t ∈ Icc 0 b, SameVelocity (w t) (v t)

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

open Filter Set _root_.MeasureTheory Analysis.Fourier
open scoped ContDiff ENNReal Topology

/-- Any compact set of reciprocal viscosities, in particular [0,C],
can be used. Both error bounds are uniform in the family parameter. -/
theorem prepare_at_common_time
    (K : Set ℝ) (hc : IsCompact K) (hp : K ⊆ Ici 0)
    {k : ℕ} (hk : 3 ≤ k) (Q : Type) [MetricSpace Q] [CompactSpace Q]
    (target : C(K × Q, SobolevVelocity k))
    (hd : ∀ x, DivergenceFree (target x).1)
    (hz : ∀ x : K × Q, x.1.val = 0 → (target x).1 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ (N : ℕ) (χ : DyadicPartition 3) (h : ℝ≥0∞), 2 < h → ∀ β > 0,
      ∃ (a : Q → Space → Space) (aₖ : C(Q, SobolevVelocity k)),
        (∃ S : Set Space, IsCompact S ∧ ∀ q, Function.support (a q) ⊆ S) ∧
        (∀ l, ∃ v : C(Q, SobolevVelocity l), ∀ q, (v q).1 =ᵐ[volume] a q) ∧
        (∀ q, ContDiff ℝ ∞ (a q) ∧ DivergenceFree (a q) ∧ VanishingMoments N (a q) ∧
          (aₖ q).1 =ᵐ[volume] a q ∧ χ.HasBesovLorentzBound h (a q) (β / 2)) ∧
        ∃ η < ε, ∀ (x : K × Q), 0 < x.1.val → ∃ y,
          Reaches x.1.val⁻¹ δ (aₖ x.2) y ∧ dist y (target x) ≤ η := by
  sorry

/-- At exponent two, small data evolve globally. Their unique Hᵏ trajectory
stays a uniform positive distance from the prescribed nonzero target. -/
theorem small_data_cannot_prepare
    (χ : DyadicPartition 3) {k : ℕ} (hk : 2 ≤ k) {ν : ℝ} (hν : 0 < ν)
    (g : SobolevVelocity k) (hg : g.1 ≠ 0) :
    ∃ ε > 0, ∀ a : SobolevVelocity k, DivergenceFree a.1 →
      χ.HasBesovLorentzBound 2 a.1 ε →
      ∃ w : ℝ → SobolevVelocity k, w 0 = a ∧
        (∀ b : ℝ, 0 ≤ b → ContinuousOn w (Icc 0 b)) ∧
        ∀ t : ℝ, 0 ≤ t → (∀ y, Reaches ν t a y ↔ w t = y) ∧ ε < dist (w t) g := by
  sorry

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
