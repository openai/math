module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.WF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusCore

/-!
# Wavefront and charge interactions

If a charge coefficient of a product has a given wavefront point in
a patch, one can split **both** the charge and the patch frequency as
sums. In particular the summands give charges on the *whole patch*,
not varying with the point of evaluation.

Shared by echo palette and radial restrictions (ADS qecho).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Wave

class StainTheory : Prop where
  wf_stain_mul
    [Request] [Design] [Block] [Loom]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f g : A → Phase → KC} {n : ℕ}
    (hf : LiftsOn (Function.uncurry f) (tile A ×ˢ Set.univ))
    (hg : LiftsOn (Function.uncurry g) (tile A ×ˢ Set.univ))
    (hp : ∀ x ∈ tile A, Phase.Per (f x))
    (ho : ∀ x ∈ tile A, Phase.Order n (f x))
    {k : Phase} (hk : k.Label) {ξ : A}
    (hw : WF (fun x => Phase.coeff (fun θ => f x θ * g x θ) k) ξ) :
    ∃ a b : Phase, ∃ η ζ : A,
      a.Label ∧ b.Label ∧ a + b = k ∧ η + ζ = ξ ∧
      WF (fun x => Phase.coeff (f x) a) η ∧
      WF (fun x => Phase.coeff (g x) b) ζ

export StainTheory (wf_stain_mul)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
