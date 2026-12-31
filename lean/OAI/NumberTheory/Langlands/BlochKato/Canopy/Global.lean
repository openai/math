module

public import OAI.NumberTheory.Langlands.BlochKato.Curve.Roof
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# SW:B:global — analysis interface

Inputs for the global estimate are the finite-mesh estimates at almost every phase, as in
the stable-track version of the method. `Canopy.Result` is the interface. `Canopy.Global`
records the conclusion of SW:B:global (once the input fields are specified); it need not
mention the pointwise budget used to prove it.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Canopy

open MeasureTheory Filter Set
open scoped Topology

/-! ## Dirichlet energy of paths on the half-line -/

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/--
Locally absolutely continuous path on the closed positive half-line with finite Dirichlet
energy. By finite energy we mean the integral of squared norm of derivative: the derivative
exists a.e. and the square is integrable. No condition on values at negative times.
-/
structure FiniteEnergy (u : ℝ → V) : Prop where
  ac : ∀ a : ℝ, 0 ≤ a → AbsolutelyContinuousOnInterval u 0 a
  diff : ∀ᵐ s ∂(volume.restrict (Ioi 0)), DifferentiableAt ℝ u s
  integrable : IntegrableOn (fun s => ‖deriv u s‖ ^ 2) (Ioi 0)

/-- Dirichlet energy (used for paths of finite energy). -/
def energy (u : ℝ → V) : ℝ := ∫ s in Ioi 0, ‖deriv u s‖ ^ 2

end

/-- Norm is little-o of square root at both ends. -/
def Soft {V : Type*} [Norm V] (u : ℝ → V) : Prop :=
  Tendsto (fun s => ‖u s‖ / √s) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun s => ‖u s‖ / √s) atTop (𝓝 0)

section
variable {V : Type*} [AddCommMonoid V] [PartialOrder V] [Module ℝ V]

/-- Nondecreasing concave. -/
def Cap (v : ℝ → V) : Prop :=
  MonotoneOn v (Ici 0) ∧ ConcaveOn ℝ (Ici 0) v
end

/-! ## The conclusions

`P` indexes primes and `I` steps. Input fields `e` (already scaled by inverse square-root rank)
and `h` (variance square root); only values at positive `s` used.
-/

variable {P I : Type*} {Ω : P → Type*} [∀ p, MeasurableSpace (Ω p)]
variable (μ : ∀ p, Measure (Ω p))

abbrev K := lp (fun p => Lp ℝ 2 (μ p)) 2

abbrev H (I : Type*) := lp (fun i : P × I => Lp ℝ 2 (μ i.1)) 2

/-- Feasibility (inequalities in each L², i.e. a.e. with exceptional sets allowed to
depend on the ray). We compare among paths starting at zero. -/
def Feasible (v c : ℝ → K μ) : Prop :=
  c 0 = 0 ∧ ∀ s : ℝ, 0 < s → ∀ p, v s p ≤ c s p

def Profile (c : ℝ → K μ) : Prop := ∀ p, Cap (fun s => c s p)

/--
Solution of the obstacle problem for `v` in the Hilbert direct sum. In particular the sum
of single-prime peaks of normalized squared height is bounded by the energy.
-/
structure Solves (v c : ℝ → K μ) : Prop where
  feasible : Feasible μ v c
  finiteEnergy : FiniteEnergy c
  soft : Soft c
  profile : Profile μ c
  least (w : ℝ → K μ) : Feasible μ v w → Profile μ w →
    ∀ s : ℝ, 0 ≤ s → ∀ p, c s p ≤ w s p
  optimal (w : ℝ → K μ) : Feasible μ v w → FiniteEnergy w →
    energy c ≤ energy w ∧ (energy c = energy w → EqOn c w (Ici 0))
  peaks : ∃ f : P → ℝ,
    (∀ p, IsLUB ((fun s => ‖v s p‖ ^ 2 / s) '' Ioi 0) (f p)) ∧
    Summable f ∧ ∑' p, f p ≤ energy c

variable (e : ∀ p, I → ℝ → Ω p → ℝ) (h : ∀ p, ℝ → Ω p → ℝ) (B : ℝ)

/--
Conclusion of SW:B:global with energy bound `B` (twice the total defect in the application).
`E` and `v` assemble the given fields in the indicated Hilbert spaces, with zero at 0.
-/
def Global : Prop :=
  ∃ (E : ℝ → H μ I) (v c : ℝ → K μ),
    E 0 = 0 ∧ v 0 = 0 ∧
    (∀ s : ℝ, 0 < s → ∀ p i, E s (p, i) =ᵐ[μ p] e p i s) ∧
    (∀ s : ℝ, 0 < s → ∀ p, v s p =ᵐ[μ p] h p s) ∧
    FiniteEnergy E ∧ Soft E ∧ Solves μ v c ∧ energy E + energy c ≤ B

/-! ## Interface -/

variable (D : ∀ p, Ω p → ℝ)

structure Budget [Fintype I] : Prop where
  integrable (p) : Integrable (D p) (μ p)
  total (S : Finset P) : ∑ p ∈ S, ∫ ω, D p ω ∂μ p ≤ B
  meas_e (p i) (s : ℝ) (hs : 0 < s) : AEMeasurable (e p i s) (μ p)
  meas_h (p) (s : ℝ) (hs : 0 < s) : AEMeasurable (h p s) (μ p)
  nonneg (p) (s : ℝ) (hs : 0 < s) : ∀ᵐ ω ∂μ p, 0 ≤ h p s ω
  mesh (M : Mesh) (p) : ∀ᵐ ω ∂μ p,
    (∑ i, ‖Curve.valueEquiv.symm (fun j : M.Index => e p i j.val ω)‖ ^ 2) +
       ‖Curve.canopy (fun j : M.Index => h p j.val ω)‖ ^ 2 ≤ D p ω

universe u v w

def Result : Prop :=
  ∀ {P : Type u} {I : Type v} {Ω : P → Type w}
    [∀ p, MeasurableSpace (Ω p)] [Fintype I]
    {μ : ∀ p, Measure (Ω p)} {e : ∀ p, I → ℝ → Ω p → ℝ}
    {h : ∀ p, ℝ → Ω p → ℝ} {B : ℝ} {D : ∀ p, Ω p → ℝ},
    Budget μ e h B D → Global μ e h B

end OAI.NumberTheory.Langlands.BlochKato.Canopy
