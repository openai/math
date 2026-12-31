module

public import OAI.Analysis.Calculus.RightDerivative.Definition
public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.PotentialTheory.BiotSavart.NewtonianKernel
public import OAI.Analysis.Fourier.RectangularTorus.Definition
public import OAI.Analysis.VectorCalculus.DifferentialForms
public import OAI.Analysis.HeatKernel.Definition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.Analysis.Calculus.JointSpatial.Calculus

/-! # Common periodic chamber equations

See Paper I (e.g. 'Equation, units and prescribed motions'), Paper III ('The chamber theorem').
All equations here are on the spatial covering space (period L), in physical coordinates.
Statements about smooth inputs use right-continuous time dependence; no uniform modulus needed.

* `VorticityEquation`: two-form evolution.
* `Impulses`: one-form evolution.
* `Passive`: passive scalar transport-diffusion (also systems thereof).
* `chamber`: solution selector for the chamber problem (velocity induced by vorticity).

We evolve forward from time a. Canonical solutions are defined even beyond the
lifespan; interpret as solutions only on intervals where the problem is well-posed
in the indicated class (in particular always with period L > 0).
Sources are the last input before the unknown in PDE predicates (`VorticityEquation` etc.), before
the initial time for solution selectors (`chamber` etc.).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.HeatKernel OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace Vorticity

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatially periodic C^k. -/
structure SpatiallyPeriodic (k : ℕ∞ω) (L : ℝ) (f : V d → E) : Prop where
  smooth : ContDiff ℝ k f
  per : IsPer L f

/-- Time or parameter family of periodic C^k functions, derivatives jointly continuous. -/
structure CxPer (k : ℕ∞ω) (L : ℝ) {T : Type*} [TopologicalSpace T]
    (f : T → V d → E) (I : Set T) : Prop extends SpatialContDiffOn k f (I ×ˢ univ) where
  per : ∀ t ∈ I, IsPer L (f t)

/-- Bounded, right continuous in all finite derivative orders up to k.
Intended for k ≤ ∞. -/
structure CxRPer (k : ℕ∞ω) (L : ℝ) (f : ℝ → V d → E) (I : Set ℝ) : Prop where
  slice : ∀ t ∈ I, SpatiallyPeriodic k L (f t)
  bdd : ∀ (m : ℕ), m ≤ k → ∃ M, ∀ t ∈ I, bcNorm m (f t) ≤ M
  tendsto : ∀ (m : ℕ), m ≤ k → ∀ t ∈ I,
    Tendsto (fun s => bcNorm m (f s - f t)) (𝓝[I ∩ Ici t] t) (𝓝 0)

/-- Weaker history regularity: bounded in C^k, measurable (mod null sets) in time
at each spatial point. For the measurable input version of `chamber`. -/
structure MeasPer (k : ℕ) (L : ℝ) (f : ℝ → V d → E) (I : Set ℝ) : Prop where
  slice : ∀ t ∈ I, SpatiallyPeriodic k L (f t)
  bdd : ∃ M, ∀ t ∈ I, bcNorm k (f t) ≤ M
  meas : ∀ x, AEStronglyMeasurable (f · x) (volume.restrict I)

/-! ### Equations -/

variable {𝕜 : Type} [RCLike 𝕜]
local notation "VF" => R3 → V 3 𝕜

/-- Transport-diffusion: ∂ₜu = ν Δu − B(v,u) + F, with B a Lie derivative.

Only expresses continuity and the right derivative, at each fixed spatial point;
pair with separate hypotheses like `CxPer` for spatial regularity. -/
def TransportEquation [NormedSpace 𝕜 E] (B : (V d → V d 𝕜) → (V d → E) → V d → E)
    (ν : ℝ → 𝕜) (v : ℝ → V d → V d 𝕜) (F u : ℝ → V d → E) (I : Set ℝ) : Prop :=
  HasDtR u (fun t x => ν t • coordLaplacian (u t) x - B (v t) (u t) x + F t x) I

/-- Two-form equation. Vorticity form with stretching when velocity solenoidal;
defined also off the constraint manifold (velocity needn't be induced or solenoidal,
two-form needn't be closed or mean-free). -/
def VorticityEquation (ν : ℝ → 𝕜) (v F w : ℝ → VF) (I : Set ℝ) : Prop :=
  TransportEquation lieTwo ν v F w I

/-- One-form equation. -/
def Impulses (ν : ℝ → 𝕜) (v F m : ℝ → VF) (I : Set ℝ) : Prop :=
  TransportEquation lieOne ν v F m I

/-- Passive scalar equation, also for vector-valued data. -/
def Passive [NormedSpace 𝕜 E] (ν : ℝ → 𝕜) (v : ℝ → VF)
    (F u : ℝ → R3 → E) (I : Set ℝ) : Prop :=
  TransportEquation advect ν v F u I

/-- The velocity in the chamber: ambient H plus self-induced field of w. -/
def induced (L : ℝ) (H w : ℝ → VF) (t : ℝ) (x : R3) : V 3 𝕜 :=
  H t x + biotSavart L (w t) x

/-- Pointwise Duhamel formula (used also for measurable incident histories in Paper III).
Integrability is not part of this definition; follows under suitable input regularity. -/
def MildVorticityEquation (ν : ℝ → 𝕜) (v F w : ℝ → VF) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∀ x,
    w t x = heat (∫ r in s..t, ν r) (w s) x +
      ∫ τ in s..t, heat (∫ r in τ..t, ν r)
        (-lieTwo (v τ) (w τ) + F τ) x

/-! ### Solution selectors -/

namespace Chamber

/-- Return the terminal state of a solution on [a,t], if any. -/
def select {X : Type*} (solves : (ℝ → X) → Set ℝ → Prop) (a : ℝ) (f : X) (t : ℝ) : X := by
  classical
  exact if h : ∃ u, solves u (Icc a t) ∧ u a = f then h.choose t else f

/-- Canonical solution of a transport equation, in the C² classical class. -/
def trSelect [NormedSpace 𝕜 E] (B : (V d → V d 𝕜) → (V d → E) → V d → E)
    (L : ℝ) (ν : ℝ → 𝕜) (v : ℝ → V d → V d 𝕜) (F : ℝ → V d → E) :=
  select (fun u I => CxPer 2 L u I ∧ TransportEquation B ν v F u I)

end Chamber

/-- Solution of the chamber equation, defined using mild formulation in C². -/
def chamber (L : ℝ) (ν : ℝ → 𝕜) (H F : ℝ → VF) : ℝ → (VF) → ℝ → VF :=
  Chamber.select (fun w I => CxPer 2 L w I ∧ MildVorticityEquation ν (induced L H w) F w I)

/-- Solution with prescribed drift v ("passive" vorticity), via C² classical equation. -/
def vorts (L : ℝ) (ν : ℝ → 𝕜) (v F : ℝ → VF) : ℝ → (VF) → ℝ → VF :=
  Chamber.trSelect lieTwo L ν v F

/-- Solution as in `vorts` but for one-forms. -/
def impulse (L : ℝ) (ν : ℝ → 𝕜) (v F : ℝ → VF) : ℝ → (VF) → ℝ → VF :=
  Chamber.trSelect lieOne L ν v F

/-- Solution as in `vorts` but for passive scalars. -/
def passive [NormedSpace 𝕜 E] (L : ℝ) (ν : ℝ → 𝕜) (v : ℝ → VF)
    (F : ℝ → R3 → E) : ℝ → (R3 → E) → ℝ → R3 → E :=
  Chamber.trSelect advect L ν v F

end Vorticity

end

end OAI.Analysis.IncompressibleFlow
