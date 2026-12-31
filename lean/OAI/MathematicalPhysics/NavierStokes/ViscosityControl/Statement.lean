module

public import OAI.Analysis.SequenceSpaces.Lorentz.Definition
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
public import OAI.Analysis.VectorCalculus.DistributionalDivergence
public import OAI.Analysis.VectorCalculus.Linear
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Event
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.ContinuousMap.Compact


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace ViscosityControl

open Set Filter
open scoped ENNReal Topology FourierTransform FastVector FastLp FastSob

theorem polynomial_order {k : ℕ} (hk : 2 ≤ k) : 2 ≤ (Weight.polynomial k).order := hk

/-!
## Dyadic size for preparation

These are the annular projections and Lorentz size of Paper V (§1,
"The threshold for small initial velocities"). Frequencies use cycles
(the Fourier convention of Mathlib).
-/

/-- A smooth homogeneous dyadic partition, specified by its base symbol.
No radiality, positivity or evenness is required. -/
structure Dyadic where
  symbol : R3 → ℂ
  smooth : ContDiff ℝ (⊤ : ℕ∞) symbol
  annular : ∃ a b : ℝ, 0 < a ∧ ∀ ξ, symbol ξ ≠ 0 → a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b
  partition : ∀ ξ : R3, ξ ≠ 0 →
    HasSum (fun j : ℤ => symbol ((2 ^ (-j) : ℝ) • ξ)) 1

namespace Dyadic

variable (χ : Dyadic)

/-- Projection with symbol `χ.symbol (2⁻ʲ ξ)`, by convolution. -/
def block (j : ℤ) (f : R3 → R3) (x : R3) : C3 :=
  ∫ y, (𝓕⁻ χ.symbol) y • ofRealVec ℂ (f (x - (2 ^ (-j) : ℝ) • y))

def band (f : R3 → R3) (j : ℤ) : ℝ :=
  (2 ^ (-j) : ℝ) * ⨆ x, ‖χ.block j f x‖

def besovLorentzQuasinorm (h : ℝ≥0∞) (f : R3 → R3) : ℝ :=
  Analysis.SequenceSpaces.Lorentz.size h
    (Analysis.SequenceSpaces.Lorentz.decreasingRearrangement (χ.band f))

/-- Auxiliary (subadditive) cost using prefix averages of the rearrangement. -/
def cost (h : ℝ≥0∞) (f : R3 → R3) : ℝ :=
  Analysis.SequenceSpaces.Lorentz.size h (Analysis.SequenceSpaces.Lorentz.cesaroMean
    (Analysis.SequenceSpaces.Lorentz.decreasingRearrangement (χ.band f)))

end Dyadic

/-!
## One initial velocity for many viscosities: simultaneous preparation

Statements of the regular-target results of Paper V.

* The main statement `Control` combines Theorem "Preparation at a common
  physical time" and the positive part of Proposition "Size and moments".
* `Readings` is Corollary "Exact observations at a regular time".
* `Endpoint` explains the condition on targets at infinite viscosity.
* `DiffusionControl` is the intermediate preparation theorem of §4.

We allow Sobolev order 3 as well, and any compact set of inverse
viscosities. As usual the spectator parameter space Q lives in Type.

Solutions and lifespans are the regular (Sobolev mild) ones. The two
coefficient arguments in these are viscosity, then coefficient of
nonlinearity. So we use (c⁻¹, 1) in physical time (c is inverse
viscosity), (1, c) in diffusion time.
-/

section

variable {k : ℕ} {Q : Type} [TopologicalSpace Q]

/-- A continuous family in every Sobolev norm, smooth, with common compact support. -/
structure SmoothFamily (a : C(Q, Sobolev k R3)) : Prop where
  smooth (q : Q) : ContDiff ℝ (⊤ : ℕ∞) (a q)
  support : ∃ K : Set R3, IsCompact K ∧ ∀ q, Function.support (a q) ⊆ K
  higher (l : ℕ) : ∃ f : C(Q, Sobolev l R3), ∀ q x, f q x = a q x

/-- The constraints imposed on a single prepared initial velocity. -/
structure Launch (N : ℕ) (χ : Dyadic) (h : ℝ≥0∞) (β : ℝ) (a : Sobolev k R3) : Prop where
  solenoidal : Solenoidal a
  moments : HasVanishingMoments N a
  cost : χ.cost h a < β / 2
  small : χ.besovLorentzQuasinorm h a < β / 2

/-- `v` really is the outcome at viscosity c⁻¹. At infinite viscosity
the outcome is zero by convention; see `Endpoint`. -/
def Outcome (a v : Sobolev k R3) (δ c : ℝ) : Prop :=
  (0 < c → (δ : EReal) < SobolevSolution.lifespan c⁻¹ 1 a ∧ SobolevSolution.solution c⁻¹ 1 a δ = v) ∧
  (c = 0 → v = 0)

end

/-- **Simultaneous preparation**. For every sufficiently short prescribed
physical time, we can prepare data `a`, independent of viscosity, whose
outcomes simultaneously approximate a prescribed target to accuracy ε.
Distances on continuous families are supremum distances. -/
def Control : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (K : Set ℝ) [CompactSpace K], K ⊆ Ici 0 →
  ∀ (Q : Type) [MetricSpace Q] [CompactSpace Q] (w : C(K × Q, Sobolev k R3)),
    (∀ x, Solenoidal (w x)) →
    (∀ x : K × Q, x.1.val = 0 → w x = 0) →
  ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
  ∀ (N : ℕ) (χ : Dyadic) (h : ℝ≥0∞), 2 < h → ∀ β > 0,
    ∃ (a : C(Q, Sobolev k R3)) (y : C(K × Q, Sobolev k R3)),
      SmoothFamily a ∧ (∀ q, Launch N χ h β (a q)) ∧
      (∀ x, Solenoidal (y x)) ∧
      (∀ x : K × Q, Outcome (a x.2) (y x) δ x.1.val) ∧
      dist y w < ε

/-- Preparation in a common short diffusion time, even at c = 0 (heat flow). -/
def DiffusionControl : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (K : Set ℝ) [CompactSpace K], K ⊆ Ici 0 →
  ∀ (Q : Type) [MetricSpace Q] [CompactSpace Q] (w : C(K × Q, Sobolev k R3)),
    (∀ x, Solenoidal (w x)) →
    (∀ x : K × Q, x.1.val = 0 → w x = 0) →
  ∀ ε > 0,
  ∀ (N : ℕ) (χ : Dyadic) (h : ℝ≥0∞), 2 < h → ∀ β > 0,
  ∀ T : ℝ, 0 < T → ∃ t ∈ Ioo 0 T,
    ∃ (a : C(Q, Sobolev k R3)) (y : C(K × Q, Sobolev k R3)),
      SmoothFamily a ∧ (∀ q, Launch N χ h β (a q)) ∧
      (∀ x : K × Q, (t : EReal) < SobolevSolution.lifespan 1 x.1.val (a x.2) ∧
        SobolevSolution.solution 1 x.1.val (a x.2) t = y x) ∧
      dist y w < ε

/-- Uniform decay at infinite viscosity. -/
def Endpoint : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (B : Set (Sobolev k R3)), IsCompact B →
  ∀ δ : ℝ, 0 < δ → ∀ ε > 0,
  ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ f ∈ B,
    (δ : EReal) < SobolevSolution.lifespan c⁻¹ 1 f ∧ ‖SobolevSolution.solution c⁻¹ 1 f δ‖ < ε

-- Explicit noncomputable to avoid compiler panic in explicitBoxing.
/-- The normed space of targets in the case without an auxiliary parameter.
Fixed by Leray projection means solenoidal. -/
noncomputable def curves (k : ℕ) (K : Set ℝ) : Submodule ℝ C(K, Sobolev k R3) where
  carrier := {w | (∀ c, HartleySpace.leray (w c) = w c) ∧ (∀ c : K, c.val = 0 → w c = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨by simp [hu, hv], fun c h => by simp [hu' c h, hv' c h]⟩
  smul_mem' := by
    rintro s u ⟨hu, hu'⟩
    exact ⟨by simp [hu], fun c h => by simp [hu' c h]⟩

/-- Exact observations at a regular time. For a single target, finitely
many bounded linear readings can be exact. -/
def Readings : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (K : Set ℝ) [CompactSpace K], K ⊆ Ici 0 →
  ∀ (w : curves k K)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : curves k K →L[ℝ] F),
  ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
  ∀ (N : ℕ) (χ : Dyadic) (h : ℝ≥0∞), 2 < h → ∀ β > 0,
    ∃ (a : Sobolev k R3) (y : curves k K),
      ContDiff ℝ (⊤ : ℕ∞) a ∧ HasCompactSupport a ∧
      Launch N χ h β a ∧
      (∀ c : K, Outcome a (y.val c) δ c.val) ∧
      dist y w < ε ∧ L y = L w

/-!
## What square summability prevents

Paper V, "Uniform control of each frequency band" and negative part of
"Size and moments". The positive part for exponents `>2` goes with the
preparation theorem.

The two threshold results in fact don't need divergence-free: for
non-solenoidal inputs here `SobolevSolution.solution` means only the projected model
equation. For Navier–Stokes take solenoidal inputs.
-/

/-- For diffusion time as in §5, set `ν = 1`. For physical time set `c = 1`. -/
def SquareThreshold : Prop :=
  ∀ χ : Dyadic,
    ∃ a₀ > 0, ∃ A₀ > 0,
      ∀ (k : ℕ), 2 ≤ k → ∀ ν c : ℝ, 0 < ν → 0 < c →
      ∀ f : Sobolev k R3, c * χ.besovLorentzQuasinorm 2 f < ν * a₀ →
        SobolevSolution.lifespan ν c f = ⊤ ∧
        ∀ t : ℝ, 0 ≤ t → ∀ j : ℤ,
          χ.band (SobolevSolution.solution ν c f t) j ≤ A₀ * χ.besovLorentzQuasinorm 2 f

/-- Apply this at a parameter where the target is nonzero. -/
def PreparationObstruction : Prop :=
  ∀ χ : Dyadic, ∀ (k : ℕ), 2 ≤ k →
    ∀ ν : ℝ, 0 < ν → ∀ target : Sobolev k R3, target ≠ 0 →
      ∃ ε > 0,
        ∀ f : Sobolev k R3, χ.besovLorentzQuasinorm 2 f < ε →
          SobolevSolution.lifespan ν 1 f = ⊤ ∧
          ∀ t : ℝ, 0 ≤ t → ε < dist (SobolevSolution.solution ν 1 f t) target


local notation "H" => Sobolev 3 R3

/-- Ball in `H³_σ`, for a solenoidal center. -/
def sigmaBall (a : H) (r : ℝ) : Set H :=
  {f | Solenoidal f ∧ dist f a < r}

/-- Smooth compactly supported solenoidal center. -/
structure TestCenter (a : H) : Prop where
  solenoidal : Solenoidal a
  smooth : ContDiff ℝ (⊤ : ℕ∞) (a : R3 → R3)
  compact : HasCompactSupport (a : R3 → R3)

/-- Eq. (bound), the envelope condition of V. For the interval bounds `m,M`
and constants `A` (position and speed), uses respectively `C⁻¹,C,C`. -/
structure Hits (C ν : ℝ) (f : H) (e : Event) : Prop
    extends Envelope C e.1 e.2 (fun t => SobolevSolution.solution ν 1 f t) where
  life : SobolevSolution.lifespan ν 1 f = e.1

def StableSingularity : Prop :=
  ∃ p : H, TestCenter p ∧
    ∃ r > 0, ∃ C : ℝ, ∀ f ∈ sigmaBall p r, ∃ e : Event, Hits C 1 f e

/-- Envelope condition and unique singular site. -/
structure First (C ν : ℝ) (f : H) (e : Event) : Prop extends Hits C ν f e where
  singular_iff : ∀ z, SingularSite e.1 z (fun t => SobolevSolution.solution ν 1 f t) ↔ z = e.2

/-- Hölder inequality (V §6.2), RHS with sup norm on data. -/
def EventEstimate (M γ : ℝ) (ν : ℝ) (f : H) (e : Event)
    (ν' : ℝ) (f' : H) (e' : Event) : Prop :=
  |e.1 - e'.1| + ‖e.2 - e'.2‖ ^ 2 ≤
    M * (‖f.toBoundedContinuous - f'.toBoundedContinuous‖ + |ν - ν'|) ^ γ

/-- Parabolic error. -/
noncomputable def discrepancy (e e' : Event) : ℝ :=
  Real.sqrt |e.1 - e'.1| + ‖e.2 - e'.2‖

/-- The curves encode first events with common constants, jointly Hölder
on `U × K`. -/
structure EventField (U : Set H) {K : Set ℝ} (curve : H → C(K, Event)) : Prop where
  first : ∃ C > 0, ∀ f ∈ U, ∀ ν : K, First C ν f (curve f ν)
  continuous : ContinuousOn (fun x : H × K => curve x.1 x.2) (U ×ˢ univ)
  holder : ∃ M > 0, ∃ γ ∈ Ioc (0 : ℝ) 1,
    ∀ f ∈ U, ∀ f' ∈ U, ∀ ν ν' : K, EventEstimate M γ ν f (curve f ν) ν' f' (curve f' ν')

def PrescribedFirstSingularities : Prop :=
  ∀ (K : Set ℝ) [CompactSpace K], K.Nonempty → K ⊆ Ioi 0 →
    ∀ (F : Finset K) (target : C(K, Event)), (∀ ν, 0 < (target ν).1) →
    ∀ G : Set ℝ, IsClosed G → (∃ g > 0, G ⊆ Ici g) → Disjoint G K →
    ∀ ε : ℝ, 0 < ε →
    ∀ (N : ℕ) (χ : Dyadic) (h : ℝ≥0∞), 2 < h → ∀ β : ℝ, 0 < β →
    ∀ (m : ℕ) (L : C(K, Event) →L[ℝ] (Fin m → ℝ)),
      ∃ a : H, TestCenter a ∧ HasVanishingMoments N a ∧
      ∃ r > 0, ∃ curve : H → C(K, Event),
        (∀ f ∈ sigmaBall a r, χ.besovLorentzQuasinorm h f < β) ∧
        EventField (sigmaBall a r) curve ∧
        (∀ f ∈ sigmaBall a r, ∀ ν : K, discrepancy (curve f ν) (target ν) < ε) ∧
        (∀ ν ∈ F, curve a ν = target ν) ∧
        L (curve a) = L target ∧
        (∀ f ∈ sigmaBall a r, ∀ ν ∈ G, SobolevSolution.lifespan ν 1 f = ⊤)

/-- At viscosity one: exact first events for amplitudes in `B`, global
regularity for amplitudes in `G`, and stability of this distinction. -/
def AlternationOnRay : Prop :=
  ∀ B G : Set ℝ, B.Finite → G.Finite → B ⊆ Ioi 0 → G ⊆ Ioi 0 → Disjoint G B →
    ∀ target : B → Event, (∀ α, 0 < (target α).1) →
      ∃ a : H, a ≠ 0 ∧ TestCenter a ∧
      ∃ r > 0, ∃ C > 0,
        (∀ α : B, First C 1 (α.val • a) (target α)) ∧
        (∀ f ∈ sigmaBall a r, ∀ α ∈ B, ∃ e, First C 1 (α • f) e) ∧
        (∀ f ∈ sigmaBall a r, ∀ α ∈ G, SobolevSolution.lifespan 1 1 (α • f) = ⊤)

def ConditionalEvents : Prop := StableSingularity → PrescribedFirstSingularities

def ConditionalRays : Prop := StableSingularity → AlternationOnRay

end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
