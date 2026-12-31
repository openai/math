module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.AdjDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Pre-box regularity API

Finite-order version of a local propagation-of-smoothness estimate as used
in PRS III.H (strict history). All backward rays reach an open set on
which the field vanishes; forcing is smooth along the sweep. Conclusions
uniform under sufficiently smooth perturbations, by a finite optical tester.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Set WJ Bichar
open Geometry (Lens)
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- A ray, propagated into the past, staying in `Ω`, ending in `T`. -/
def Exits (g : Met) (Ω T : Set (V 4)) (z : V 4) (q : V 3) (t : ℝ) : Prop :=
  t < z 0 ∧ Through g Ω (z 0) (sp z, q) t ∧ tx t (ray g (z 0) (sp z, q) t).1 ∈ T

/-- Simple backwards sweep from all points in `E`. -/
def Sweep (g : Met) (Ω T E : Set (V 4)) : Prop :=
  ∀ z ∈ E, ∀ q : V 3, q ≠ 0 → ∃ t, Exits g Ω T z q t ∧
    ∀ s ∈ Ico t (z 0), Lens g (z 0) (sp z, q) s

/-- Generous differentiability order for the hypotheses. -/
def preLoss (j : ℕ) : ℕ := 200 * (j + 20) ^ 2

class PreAPI : Prop where
  /-- A-priori estimate on a backward-ray sweep. -/
  pre_box
    {I : Type} [Fintype I] {Ω T E : Set (V 4)}
    {p₀ : V 4 → LC I ℝ} {g : Met}
    (j : ℕ)
    (hΩ : IsOpen Ω) (hT : IsOpen T) (hE : IsCompact E)
    (hg : ∀ x ∈ Ω, Regular g x)
    (hp : ContDiffOn ℝ (preLoss j) p₀ Ω)
    (ha : ∀ x ∈ Ω, ∃ d : ℝ, 0 < d ∧ (p₀ x).a = d • (g x)⁻¹)
    (hs : Sweep g Ω T E) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (p : V 4 → LC I ℝ) (u : V 4 → I → ℝ) (M : ℝ),
        ContDiffOn ℝ ∞ p Ω →
        (∀ x ∈ Ω, jnorm (preLoss j) (p - p₀) x ≤ ε) →
        ContDiffOn ℝ ∞ u Ω →
        (∀ x ∈ Ω ∩ T, u x = 0) →
        (∀ x ∈ Ω, ‖u x‖ ≤ M) →
        (∀ x ∈ Ω, jnorm (preLoss j) (act p u) x ≤ M) →
        ∀ x ∈ E, jnorm j u x ≤ C*M

export PreAPI (pre_box)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
