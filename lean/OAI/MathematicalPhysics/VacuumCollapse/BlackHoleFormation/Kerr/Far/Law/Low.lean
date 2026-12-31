module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Budget
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps

/-!
# Low pointwise output in the radiation region

Through slightly fewer orders than in the top energies we get
uniform-in-angle and time output; time decay of dangerous connection
coefficients is measured in a weighted ℓ² over time slabs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

structure Low (s : Law P W A) (w : Wave d P W A)
    (N : ℕ) (ε : Hy ℝ) (θ : Bool) (t : d.Time) : Prop where
  point (z : ∀ [UIdx], d.zone.Loc) : Ev (z.val 0 ≤ t.val) → Ev (x z ≤ 1/8) →
    Jet.ZCap z (N - 20) θ w.u (ε * x z ^ (-13/8 : ℝ)) ∧
    Jet.ZCap z (N - 20) θ (s.v w) (ε * x z ^ (-5/8 : ℝ)) ∧
    Jet.ZCap z (N - 15) θ w.a ε
  deep : Often fun n B =>
    ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ∈ slab t.val n) → Ev (x z ≤ 1/8) →
      Jet.ZCap z (N - 15) θ (s.deep w) (ε * B / ((2 : Level).weight (z.val 0)))

lemma Low.peak {s : Law P W A} {w : Wave d P W A}
    {N : ℕ} {ε : Hy ℝ} {θ : Bool} {t : d.Time}
    (h : s.Low w N ε θ t) : s.Peak w N ε θ t :=
  fun z ht hx => (h.point z ht hx).2.2.map s.drop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law
