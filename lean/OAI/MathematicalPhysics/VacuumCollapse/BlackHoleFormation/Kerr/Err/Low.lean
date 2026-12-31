module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.StrataPoint

/-!
# Low order budgets

Small compared to the highest energy orders, but still many derivatives.
`Low` uses the strongest time weight, and an ℓ² norm of suprema over slabs.
`Thin` allows negative powers of x; serves only as input to the extraction argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {d : Drum}

abbrev Low (e : Err d) (N : ℕ) (ε : Hy ℝ) (b : Bool) (t : d.Time) : Prop :=
  Often fun k A => ∀ z : ∀ [UIdx], d.zone.Loc,
    Ev (z.val 0 ∈ slab t.val k) → 1 ≲ x z.val →
    e.PCap z (N-25) b (ε*A/(3 : Level).weight (z.val 0))

abbrev Thin (e : Err d) (ε : Hy ℝ) (t : d.Time) : Prop :=
  Often fun k A => ∀ z : ∀ [UIdx], d.zone.Loc,
    Ev (z.val 0 ∈ slab t.val k) → Ev (x z.val ≤ 1/8) →
    ‖e.w z‖ ≲ ε*A/(3 : Level).weight (z.val 0) * x z.val ^ (-23/8 : ℝ)

lemma Low.restrict {e : Err d} {N : ℕ} {ε : Hy ℝ} {b : Bool} {s t : d.Time}
    (h : e.Low N ε b t) (hst : s ≤ t) : e.Low N ε b s :=
  Major.mono h fun _ _ h z hz =>
    h z (((Drum.Time.le_iff.mp hst).and hz).mono fun h => slab_mono h.1 h.2)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err
