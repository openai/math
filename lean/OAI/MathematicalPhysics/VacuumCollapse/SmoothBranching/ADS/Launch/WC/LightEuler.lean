module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core

/-!
# Light as a linearized solution at the wall

The linear perturbations used as knobs (`light`) solve the linearized
equations on a launch neighborhood and vanish to third order at the
wall (`LightWall`). Even though we change such a perturbation to use it
in a genuine family, at this linear stage there is a strong property of
the *straight pencil itself*. Its Euler defect
z⁻²(Ric(γ) + 3 γ), with γ the physical metric, extends smoothly across
the wall; moreover it vanishes through first order in the pencil parameter.
This allows using the canonical lift and its Jacobi identities (`LightEuler`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Canvas
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open Ultra Years Soft.Geo

variable [Request] [Design] [Scene] [Dial] [Motives]

class LightWall : Prop where
  pencil : Ev (∀ a : Axle, ∀ p : V 4,
    |p 0| ≤ 50 * r0 → rad (sp p) ≤ π / 2 → Pencil (light a) p)

class LightEuler : Prop where
  euler : Ev (∀ a : Axle, ∃ r : ℝ → Tensor, ∀ p : V 4,
    |p 0| ≤ 40 * r0 → rad (sp p) ≤ π / 2 →
      (∀ᶠ q in 𝓝 p, Skin.polar.Pencil emptyMetric (light a) r q) ∧
      r 0 p = 0 ∧ HasDerivAt (fun t => r t p) 0 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC
