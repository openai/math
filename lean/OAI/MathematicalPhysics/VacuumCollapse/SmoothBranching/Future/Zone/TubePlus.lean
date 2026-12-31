module

public import Mathlib.Basic.Real.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs

/-! Additional local optics for the future construction. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone

set_option autoImplicit false

open Set Filter PDE
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-- All levels are null. -/
def Optical (r τ : ℝ) (g : V 4 → Mat 4 4) : Prop :=
  ∀ z ∈ box r τ, bil (g z)⁻¹ ν ν = 0

/-- Tubes through deeper events, with seam also deeper, and any of an
open set of spatial momenta. -/
def HasDeepTubes (τ : ℝ) (g : V 4 → Mat 4 4) : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∀ q ∈ patch τ, b < depth q →
    ∀ᶠ p in 𝓝 (Pi.single 0 1 : V 3), ∃ K φ, Confined τ K ∧
      Tube (window τ) K g q φ ∧ grad φ q = Bichar.wav (g q) p ∧
      K ∩ {z | z 0 = 0} ⊆ copies4 {z ∈ box 50 τ | b < depth z}

class TubePlusAPI : Prop where
  deep : ∀ᶠ τ in 𝓝[>] (0 : ℝ), NearFlat (fun g => Optical 100 τ g → HasDeepTubes τ g)
  eikonal {g : V 4 → Mat 4 4} (hg0 : g 0 = eta 4)
      (hg : ∀ᶠ z in 𝓝 0, Sliced (g z) ∧ ContDiffAt ℝ ∞ g z ∧
        (depth z = 0 → bil (g z)⁻¹ ν ν = 0)) :
      ∃ φ : V 4 → ℝ, grad φ 0 = ν ∧ ∀ᶠ z in 𝓝 0,
        ContDiffAt ℝ ∞ φ z ∧ bil (g z)⁻¹ (grad φ z) (grad φ z) = 0 ∧
        Real.sign (φ z) = Real.sign (depth z)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone
