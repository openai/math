module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSym

/-!
# Half-wave dispersion

Elementary properties of `dPi`. The parameter is the metric `g`
(not its inverse), as for `hroot`. The half-wave dispersion is
extended homogeneously over the punctured covariable, flattened near
the time axis, with the desired root on a wide cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

structure Dispersion (g : Mat 4 4) : Prop where
  smooth (s : Sense) (ζ : V 4) (hne : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Mat 4 4 × V 4 => dPi x.1 s x.2) (g, ζ)
  zero (s ζ) : dPi g s ζ = 0 ↔ ζ = rootCov g s (space ζ)
  root_close (s ξ) : |hroot g s ξ - rad ξ| ≤ 0.0001 * rad ξ

class DispersionAPI : Prop where
  dPi_cone (g : Mat 4 4) (s : Sense) (ζ : V 4)
    (h : |s.val * (-ζ 0) - rad (space ζ)| ≤ 0.82 * rad (space ζ)) :
    dPi g s ζ = s.val * (-ζ 0) - hroot g s (space ζ)
  dPi_flat (g : Mat 4 4) (s : Sense) (ζ : V 4) (h : |ζ 0| ≤ ‖ζ‖ / 50) :
    dPi g s ζ = freeDisp s (-ζ 0) (rad (space ζ))
  dPi_eta (s ζ) : dPi ESU.eta s ζ = freeDisp s (-ζ 0) (rad (space ζ))
  dPi_neg (g s ζ) : dPi g (-s) (-ζ) = dPi g s ζ
  dPi_rotate (R : Mat 3 3) (B : Mat 4 4) (ho : Bᵀ * B = 1)
    (hv : ∀ t ξ, B *ᵥ vecT t ξ = vecT t (R *ᵥ ξ)) (g s ζ) :
    dPi (B * g * Bᵀ) s (B *ᵥ ζ) = dPi g s ζ
  dPi_smul (g s ζ) {r : ℝ} (hr : 0 < r) : dPi g s (r • ζ) = r * dPi g s ζ
  dispersion : ∀ᶠ g in 𝓝 ESU.eta, Dispersion g

export DispersionAPI (dPi_cone dPi_flat dPi_eta dPi_neg dPi_rotate dPi_smul)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
