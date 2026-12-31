module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.StrataPoint
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeProbes

/-!
# Compact-region budget

The currency for passing estimates between different methods (extraction,
curvature estimates, gauge, far end).

* `Err.Compact` for a level means we control both error fields on all the compact
part (every `x` not infinitesimal). This has a bulk and a slice component; we
require the slice estimate on **all** slices in the prefix being considered.
The price cap at each probe is comprised of the comparison scale times probe
amplitude, divided by the level's temporal weight. Notice `Err.Tier` here:
if estimating through order `n` at this level, this budget is through order
`n` at `x ≤ 0.27` but otherwise only through `n-1`. (Thus the *top* derivative
in the curvature estimates at trapping has not been charged here.)
* `Err.Collar` is the same but on the fixed inner annulus `x ≥ 1/8`. This allows
an internal estimate and first-exit detection.
* `Err.Apron` is the complementary part of `Err.Compact` (`x ≤ 1/8`),
bridge to the far-end method.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open SmoothBranching.CEFE

open SmoothBranching.Ultra Filter

variable {d : Drum}

/-- Compact-region budget (localized to any predicate on points). -/
structure Strata (e : Err d) (region : (∀ [UIdx], d.zone.Loc) → Prop)
    (N : ℕ) (ε : Hy ℝ) (b : Bool) (t : d.Time) (l : Level) : Prop where
  bulk : ∀ᶠ p in t.bulk.probes, region p.x →
    e.Tier p.x (l.order N) b (ε*p.A/l.weight (p.x.val 0))
  slice (r : d.Time) : r ≤ t → ∀ᶠ p in r.slice.probes, region p.x →
    e.Tier p.x (l.order N) b (ε*p.A/l.weight (p.x.val 0))

section
variable (e : Err d) (N : ℕ) (ε : Hy ℝ) (b : Bool) (t : d.Time) (l : Level)

/-- Compact-region budget. -/
abbrev Compact := e.Strata (fun z => 1 ≲ x z.val) N ε b t l

/-- Compact-region budget restricted to the inner annulus. -/
abbrev Collar := e.Strata (fun z => Ev (1/8 ≤ x z.val)) N ε b t l

/-- Compact-region budget in the outer region (still non-infinitesimal radius). -/
abbrev Apron := e.Strata (fun z => 1 ≲ x z.val ∧ Ev (x z.val ≤ 1/8)) N ε b t l

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err
