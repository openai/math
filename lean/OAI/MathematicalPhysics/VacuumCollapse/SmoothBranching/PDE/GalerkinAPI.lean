module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymEnergy
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Symmetric hyperbolic equations: existence core

Integer Sobolev order, periodic 3-space. Symmetry is with respect to any fixed positive
definite form. No spatial locality is required of the coefficients; the estimates and
pointwise continuity on a Sobolev ball suffice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

@[expose] public section

open Set Filter Topology

local notation "X" => Fin 3 → ℝ

namespace Galerkin

/-- Quasilinear existence on the whole open strip, with bound linear in data size.
`K` bounds the coefficients and controls the growth of `F`. It suffices to supply the
coefficient assumptions on a ball of radius `ρ`, if data size `δ` is small relative to
`ρ`. Continuity here uses the pointwise topology. -/
abbrev Existence : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ), IsEnergy B → ∀ (m : ℕ), 8 ≤ m →
    ∀ T K : ℝ, 0 ≤ T → 0 ≤ K →
    ∃ C > 0, ∀ a τ b δ ρ : ℝ, τ ∈ Ioo a b → b - a ≤ T → 0 ≤ δ → C * δ ≤ ρ →
      ∀ (A : ℝ → (X → E) → Fin 3 → X → E →L[ℝ] E) (F : ℝ → (X → E) → X → E),
      ContinuousOn (Function.uncurry A) (Ioo a b ×ˢ {v | HBall m v ρ}) →
      ContinuousOn (Function.uncurry F) (Ioo a b ×ˢ {v | HBall m v ρ}) →
      (∀ t ∈ Ioo a b, ∀ r ≤ ρ, ∀ v, HBall m v r →
        (∀ i x, IsSym B (A t v i x)) ∧ (∀ i, HBall m (A t v i) K) ∧
        HBall m (F t v) (K * (δ + r))) →
      ∀ v₀, HBall m v₀ δ → ∃ u : ℝ → X → E, u τ = v₀ ∧
        ∀ t ∈ Ioo a b, HBall m (u t) (C * δ) ∧
          ∀ x, HasDerivAt (fun s ↦ u s x)
            ((∑ i, A t (u t) i x (pd i (u t) x)) + F t (u t) x) t

/-- Periodic homogeneous uniqueness without global bounds. -/
abbrev Uniqueness : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a τ b}, τ ∈ Ioo a b → ∀ (B : E →L[ℝ] E →L[ℝ] ℝ), IsEnergy B →
    ∀ (A : Fin 3 → (Fin 4 → ℝ) → E →L[ℝ] E) (u : (Fin 4 → ℝ) → E),
    (∀ i, ContDiffOn ℝ 1 (A i) (slab (Ioo a b))) →
    ContDiffOn ℝ 1 u (slab (Ioo a b)) →
    (∀ t ∈ Ioo a b, ∀ i, IsPeriodic (slice (A i) t)) →
    (∀ t ∈ Ioo a b, IsPeriodic (slice u t)) →
    (∀ y ∈ slab (Ioo a b), ∀ i, IsSym B (A i y)) →
    (∀ y ∈ slab (Ioo a b), ∃ C : ℝ, ∀ᶠ z in 𝓝 y,
      ‖pd 0 u z - ∑ i, A i z (pd i.succ u z)‖ ≤ C * ‖u z‖) →
    slice u τ = 0 →
    EqOn u 0 (slab (Ioo a b))

end Galerkin

class GalerkinAPI : Prop where
  galerkin : Galerkin.Existence
  zero_of_energy : Galerkin.Uniqueness

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
