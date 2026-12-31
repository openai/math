module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon.Whirls

/-!
# Localization of long photon-ring rays

ADS. Isolate the needed part (capture
into the direction-test cone); use direct Hamiltonian bounds even during
torus crossings. Thus large first derivatives allowed inside tiny meridional
boxes. See implementation for the speed barrier replacing a need to
coarse-grain there.

All envelopes are in the physical compact units. The spin is √3·s/2,
the torus concentration parameter F. Both 1/s and F large, with no rate
assumption.

We also set a very-slowly-shrinking cone aperture here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

@[expose] public section

noncomputable section

open Sky.Photon
open scoped Matrix.Norms.Elementwise

def nearby (s F : ℝ) (x : V 4) : Prop :=
  |R s x - 0.005| ≤ F ^ (-0.8 : ℝ) ∧ |x 3| ≤ s * F ^ (-0.8 : ℝ)

def mite (s F : ℝ) (c : Fin 4 → ℝ) (x : V 4) : Prop :=
  (∃ i, |R s x - c i| ≤ F ^ (-1.4 : ℝ)) ∧ |x 3| ≤ s * F ^ (-1.4 : ℝ)

def Bounds (s F : ℝ) (c : Fin 4 → ℝ) (g : Field4) (x : V 4) : Prop :=
  let e := g - Kerr.bl (√3 * s / 2)
  let j := fderiv ℝ e x
  ‖e x‖ ≤ s / F ^ (0.01 : ℝ) ∧
  (¬ nearby s F x → ∀ i, ‖j (Pi.single i 1)‖ ≤ s / F ^ (0.01 : ℝ)) ∧
  (nearby s F x → ¬ mite s F c x → ∀ i, ‖j (Pi.single i 1)‖ ≤ s * F ^ (0.6 : ℝ)) ∧
  (mite s F c x → (∀ i, ‖j (Pi.single i 1)‖ ≤ F ^ (1.1 : ℝ)) ∧
    ‖j (tx 0 (sp x))‖ ≤ s * F ^ (0.6 : ℝ))

def captures (F s a : ℝ) : Prop :=
  ∀ c : Fin 4 → ℝ, (∀ i, |c i - 0.005| ≤ F ^ (-0.95 : ℝ)) →
  ∀ g : Field4,
    (∀ x ∈ Band, ContDiffAt ℝ 2 g x ∧ (g x).IsSymm ∧ Bounds s F c g x) →
    ∀ η : ℝ, a ^ 3 ≤ η → Moon s η g

/-- Diagonal aperture. -/
def slow (F s : ℝ) : ℝ :=
  (√(Real.log F))⁻¹ + sInf {a | 0 ≤ a ∧ captures F s a}

class MoonTheory : Prop where
  capture (ε : ℝ) : 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ F s : ℝ, δ⁻¹ ≤ F → 0 < s → s ≤ δ →
    (√(Real.log F))⁻¹ ≤ slow F s ∧ slow F s ≤ ε ∧ captures F s (slow F s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
