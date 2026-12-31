module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Advancing kernels for symmetric divergence

A building block for cap-supported stress correction and supported constraint
correction. On a torus in coordinates we invert divergence on symmetric
2-tensors, up to a smoothing endpoint. Both operators propagate support along
a narrow cone of velocities, which can be directed to advance into a support set.
We include corresponding smoothing operators with short displacement.

Bounds on arbitrary Sobolev levels in the sense of `Micro.torGauge`; thus all
inputs are continuous, not distributions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Set
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {n : ℕ}
local notation:max "H " s:max => torGauge (n := n) (sob s)

structure Pipe (K : Set (V n))
    (P : ℝ → (V n → V n) →ₗ[ℝ] (V n → Mat n n))
    (B : ℝ → (V n → V n) →ₗ[ℝ] (V n → V n)) : Prop where
  symm (ε f x) : (P ε f x).IsSymm
  identity ⦃ε⦄ : ε ∈ Ioc 0 1 → ∀ ⦃f⦄, TPer f → ContDiff ℝ 1 f → ∀ x i,
    ∑ j, pd j (P ε f) x i j = f x i - B ε f x i
  prop_P ⦃ε⦄ : ε ∈ Ioc 0 1 → ∀ ⦃f⦄, TPer f → Continuous f → ∀ ⦃x⦄,
    P ε f x ≠ 0 → ∃ v ∈ K, ∃ t ∈ Icc 0 ε, f (x - t • v) ≠ 0
  prop_B ⦃ε⦄ : ε ∈ Ioc 0 1 → ∀ ⦃f⦄, TPer f → Continuous f → ∀ ⦃x⦄,
    B ε f x ≠ 0 → ∃ v ∈ K, f (x - ε • v) ≠ 0
  gain (s : ℝ) : ∃ C > 0, ∀ ε ∈ Ioc 0 1, (H s).op (H (s+1)) (P ε) C
  small (s : ℝ) : ∃ C > 0, ∀ ε ∈ Ioc 0 1, (H s).op (H s) (P ε) (C * ε)
  smoothing (s t : ℝ) ⦃ε⦄ : ε ∈ Ioc 0 1 → ((H s).op (H t)).mem (B ε)
  /-- The piece outside a small radius is smooth; we record an order needed
  for the pointwise estimate in dimension four. -/
  outside : ∃ C > 0, ∀ δ ∈ Ioc 0 1, (H 0).op (H 3) (P 1 - P δ) (C * (δ ^ 2)⁻¹)
  sup : ∃ C > 0, ∀ ε ∈ Ioc 0 1, ∀ ⦃f⦄, TPer f → Continuous f → ∀ ⦃r⦄, (∀ x, ‖f x‖ ≤ r) →
    (Continuous (P ε f) ∧ TPer (P ε f)) ∧ ∀ x, ‖P ε f x‖ ≤ C * ε * r

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Step (K : Set (V n)) (S : ℝ → (V n → E) →ₗ[ℝ] (V n → E)) : Prop where
  prop ⦃R⦄ : 1 ≤ R → ∀ ⦃f⦄, TPer f → Continuous f → ∀ ⦃x⦄,
    S R f x ≠ 0 → ∃ v ∈ K, f (x - R⁻¹ • v) ≠ 0
  bound (s t : ℝ) (hst : s ≤ t) : ∃ C > 0, ∀ R ≥ 1,
    (H s).op (H t) (S R) (C * R ^ (t-s))
  err (s t : ℝ) (hts : t ≤ s) (hst : s ≤ t+1) : ∃ C > 0, ∀ R ≥ 1,
    (H s).op (H t) (fun f => f - S R f) (C * R ^ (t-s))

class API : Prop where
  pipe {n : ℕ} (hn : 0 < n) {U : Set (V n)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∃ P B, Pipe K P B
  step {n : ℕ} (hn : 0 < n)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (V n)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∃ S, Step (E := E) K S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube
