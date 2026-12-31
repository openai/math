module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Boot in time with feedback

A qualitative lemma upgrading a spatial wave estimate using
regularity of coefficients, forcing and senders.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

class ThermAPI : Prop where
  boot {I : Type} [Fintype I] {l : Machine I} {c : Shop} {T : Set ℝ} {r s : ℝ} {j : ℕ}
      {f u : Ground (I → ℝ)} :
    Span T → l.Window T → 30 ≤ s → j + 10 ≤ s →
    l.Ready c r T → l.choice = .actual → l.k = 0 → l.Sol c s T f u →
    (Tri (s-2) j T).mem l.lc →
    (∀ i < l.delay.count, (Tri (s-2) j T).mem (l.delay.sender i)) →
    (Tri (s-2) j T).mem f →
    (Tri s (j+2) T).mem u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
