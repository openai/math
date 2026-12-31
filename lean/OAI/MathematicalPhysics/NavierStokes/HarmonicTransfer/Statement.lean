module

public import OAI.Geometry.Euclidean.ToroidalShell
public import OAI.MeasureTheory.Integral.IntegralLpNorm

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import OAI.Analysis.ODE.CompleteFlow.Definition
public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus OAI.MeasureTheory.Integral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Filter Function _root_.MeasureTheory Set
open scoped ContDiff

/-! ## Prescribed local flows -/

/-- The fields are infinitely differentiable at each point (including
at time endpoints; ordinary derivatives on the ambient space, with a
neighborhood for each finite order);
the equations are required on the stated interval. -/
structure SmoothFlow (u : ℝ → R3 → R3) (p : ℝ → R3 → ℝ)
    (f : ℝ → R3 → R3) (I : Set ℝ) : Prop where
  u_smooth : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ (uncurry u) (t, x)
  p_smooth : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ (uncurry p) (t, x)
  f_smooth : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ (uncurry f) (t, x)
  div : ∀ t ∈ I, ∀ x, coordDivergence (u t) x = 0
  momentum : ∀ t ∈ I, ∀ x, deriv (u · x) t + advect (u t) (u t) x + grad (p t) x = f t x

/-- Uniform spatial L² bound (used for smooth fields). -/
def FiniteEnergy (u : ℝ → R3 → R3) (I : Set ℝ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ I, integralLpNorm (u t) 2 volume ≤ ENNReal.ofReal C

/-- Localization assertion on vorticity and force. Used with closed `layer t`, so they
contain the closed supports as well. -/
def Supported (u f : ℝ → R3 → R3) (I : Set ℝ) (layer : ℝ → Set R3) : Prop :=
  ∀ t ∈ I, ∀ x ∉ layer t, f t x = 0 ∧ curl (u t) x = 0

/-- One convention for the H^k norm of a smooth function: sum of L² norms of ordered
partial derivatives to order k inclusive. -/
def hNorm (k : ℕ) (g : R3 → R3) : ENNReal :=
  ∑ n ∈ Finset.range (k + 1), ∑ is : Fin n → Fin 3, integralLpNorm
    (iteratedPartialDeriv (List.ofFn is) g) 2 volume

/-- Paper II Theorem 1.1: Prescribed local flows. -/
def PrescribedLocalFlows : Prop :=
  ∀ (m : ℕ) (a : Fin m → R3) (r : Fin m → ℝ) (h : Fin m → ℝ → R3 → ℝ),
    let I := Set.Icc (0 : ℝ) 1
    let K := fun i => Metric.closedBall (a i) (r i)
    (∀ i, 0 ≤ r i) →
    Pairwise (Function.onFun Disjoint K) →
    (∀ i, ∃ U : Set R3, IsOpen U ∧ K i ⊆ U ∧
      ContDiffOn ℝ ∞ (uncurry (h i)) (I ×ˢ U) ∧
      ∀ t ∈ I, ∀ x ∈ U, coordLaplacian (h i t) x = 0) →
    ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ u p f, SmoothFlow u p f I ∧ FiniteEnergy u I ∧
        (∀ i, ∀ t ∈ I, ∀ x ∈ K i, u t x = grad (h i t) x) ∧
        (∃ S : Set R3, IsCompact S ∧ (∀ i, Disjoint S (K i)) ∧
          Supported u f I (fun _ => S)) ∧
        (⨆ t ∈ I, ⨆ j ≤ k, hNorm k (fun x => iteratedDeriv j (f · x) t)) < ENNReal.ofReal ε

/-! ## Single-layer emission -/

/-- Model closed layer: a torus times an interval. In cylindrical
coordinates it is given by 1 ≤ (r−4)² + z² ≤ 4. -/
abbrev torusShell : Set R3 := Geometry.Euclidean.toroidalShell

/-- A closed toroidal layer, presented via a smooth embedding
of an open neighbourhood of `torusShell`. -/
abbrev IsToroidal (S : Set R3) : Prop := Geometry.Euclidean.IsToroidalShell S

/-- A material toroidal layer carrying the vorticity and the Euler force.
As used here, `b` is smooth bounded with bounded derivatives, so
`flow b s t` is the particle map. -/
structure Layer (I : Set ℝ) (b f : ℝ → R3 → R3) (S : ℝ → Set R3) : Prop where
  compact : ∀ t ∈ I, IsCompact (S t)
  shape : ∀ t ∈ I, IsToroidal (S t)
  motion : ∀ s ∈ I, ∀ t ∈ I, flow b s t '' S s = S t
  vort : ∀ t ∈ I, Function.support (curl (b t)) ⊆ interior (S t)
  force : ∀ t ∈ I, Function.support (f t) ⊆ interior (S t)

/-- Observed jet in the Galilean frame. Here the velocity is curl-free and
divergence-free on a neighborhood of the observation point: `Harmonic.SolidHarmonic.VJet.taylor`
gives the exact velocity Taylor polynomial. -/
def observed (d : ℕ) (b : ℝ → R3 → R3) (v : R3) (t : ℝ) : VJet d :=
  VJet.taylor d (fun x => b t (x - t • v) + v) 0

/-- Uniform-in-time decay. -/
def Decays (u : ℝ → R3 → R3) (I : Set ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ t ∈ I, ∀ x, ‖iteratedFDeriv ℝ k (uncurry u) (t, x)‖ ≤ C / (1 + ‖x‖) ^ 2

/-- Emission with given cost and accuracy. `JetBoundOn k 1 1` is a C^k bound
(using weight 1/j! on the operator norm of each j-th derivative). For
particle maps, both directions are covered by quantifying over all pairs
of times. Error is measured up through k time derivatives with the
`VJet` norm (maximum over degrees of potential tensor norms; equivalent
to maximum of velocity polynomial coefficient sizes for fixed d). -/
def Emits {d : ℕ} (target : ℝ → VJet d) (k : ℕ) (cost accuracy : ℝ) : Prop :=
  let I := Icc (0 : ℝ) 1
  ∃ b p f S, ∃ v : R3,
    SmoothFlow b p f I ∧
    FiniteEnergy b I ∧
    Decays b I ∧
    Layer I b f S ∧
    (∀ t ∈ I, Disjoint (S t) (Metric.closedBall (-(t • v)) (1 / 2))) ∧
    (∀ t ∈ I, ∀ j ≤ d, iteratedFDeriv ℝ j (VJet.eval (observed d b v t)) 0 =
      iteratedFDeriv ℝ j (fun x => b t (x - t • v) + v) 0) ∧
    (∀ s ∈ I, ∀ t ∈ I, ∀ x,
      flow b s s x = x ∧
      HasDerivWithinAt (flow b s · x) (b t (flow b s t x)) I t ∧
      flow b t s (flow b s t x) = x) ∧
    JetBoundOn k 1 1 (uncurry f) (I ×ˢ univ) accuracy ∧
    (∀ j ≤ k, ∀ t ∈ I,
      ‖iteratedDerivWithin j (observed d b v - target) I t‖ ≤ accuracy) ∧
    (∀ t ∈ I, S t ⊆ Metric.closedBall 0 cost) ∧
    ‖v‖ ≤ cost ∧
    JetBoundOn k 1 1 (uncurry b) (I ×ˢ univ) cost ∧
    JetBoundOn k 1 1 (uncurry (fun t => curl (b t))) (I ×ˢ univ) cost ∧
    ∀ s ∈ I, ∀ t ∈ I, JetBoundOn k 1 1 (flow b s t) (S s) cost

/-- Paper II Theorem 1.2, including n-dependent targets. We only require
the estimates on [0,1] itself. -/
def SingleLayerEmission : Prop :=
  let I := Icc (0 : ℝ) 1
  ∃ (η : ℝ) (C : ℕ → ℝ), 0 < η ∧
    (∀ (d : ℕ) (p : ℝ → VJet d), ContDiffOn ℝ ∞ p I →
      ∀ (A : ℝ) (k : ℕ), ∀ᶠ n : ℕ in atTop, Emits p k ((n : ℝ) ^ (C k)) ((n : ℝ) ^ (-A))) ∧
    (∀ (d : ℕ) (p : ℕ → ℝ → VJet d), (∀ n, ContDiffOn ℝ ∞ (p n) I) →
      (∀ j, ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ I,
        ‖iteratedDerivWithin j (p n) I t‖ ≤ c * (n : ℝ) ^ η) →
      ∀ (A : ℝ) (k : ℕ), ∀ᶠ n : ℕ in atTop, Emits (p n) k ((n : ℝ) ^ (C k)) ((n : ℝ) ^ (-A)))

/-- For using Theorem 1.2 to prove Theorem 1.1. -/
class EmissionTheorem : Prop where
  statement : SingleLayerEmission

/-! ## Auxiliary: energy from pointwise decay -/

theorem eLpNorm_of_decay {s : ℝ} (hs : 3 < s * 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : R3 → R3, ∀ C : ℝ,
      (∀ x, ‖f x‖ ≤ C / (1 + ‖x‖) ^ s) →
      integralLpNorm f 2 volume ≤ ENNReal.ofReal (C * B) := by
  let w (x : R3) := (1 + ‖x‖) ^ (-s)
  have hw (x) : ‖w x‖ = (1 + ‖x‖) ^ (-s) :=
    Real.norm_of_nonneg (by positivity)
  have hi : MemLp w 2 volume := by
    have hc : Continuous w :=
      (continuous_const.add continuous_norm).rpow continuous_const (fun x ↦
        .inl (by change 1 + ‖x‖ ≠ 0; positivity))
    rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable (by norm_num) (by norm_num)]
    have he (x) : ‖w x‖ ^ (2 : ENNReal).toReal = (1 + ‖x‖) ^ (-(s * 2)) := by
      rw [hw, ENNReal.toReal_ofNat, ← Real.rpow_mul (by positivity), neg_mul]
    simp_rw [he]
    exact integrable_one_add_norm (by simpa [R3, V] using hs)
  refine ⟨_, ENNReal.toReal_nonneg (a := eLpNorm w 2 volume), fun f C h ↦ ?_⟩
  rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hi.eLpNorm_ne_top]
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (by simpa using h 0)
  rw [← Real.enorm_of_nonneg hC, ← eLpNorm_const_smul C]
  apply integralLpNorm_le (hi.const_smul C).aestronglyMeasurable
  intro x
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC,
    hw, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  exact h x

theorem FiniteEnergy.of_decay {I : Set ℝ} {u : ℝ → R3 → R3} {s C : ℝ} (hs : 3 < s * 2)
    (h : ∀ t ∈ I, ∀ x, ‖u t x‖ ≤ C / (1 + ‖x‖) ^ s) : FiniteEnergy u I := by
  obtain ⟨B, -, hB⟩ := eLpNorm_of_decay hs
  exact ⟨_, fun t ht ↦ hB _ _ (h t ht)⟩

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
