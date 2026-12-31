module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cut

/-!
# Full cuts

All latitude parameters strictly above one test equations everywhere.
As in `Render.region_two` (`PRS`). The strictly increasing marker
`Cyl.cutAll` is for compatibility with code originally using `Cyl.cut`
to mark an increasing family of tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

def cutAll (r : ℝ) : ℝ := 1 + Real.exp r

theorem cutAll_pos (r : ℝ) : 1 < cutAll r :=
  lt_add_of_pos_right _ (Real.exp_pos _)

theorem cutAll_strictMono : StrictMono cutAll :=
  fun _ _ h => add_lt_add_right (Real.exp_strictMono h) _

theorem cutAll_strictMonoOn : StrictMonoOn cutAll (Ioi 0) :=
  cutAll_strictMono.strictMonoOn _

theorem contDiffAt_cutAll {k : ℕ∞ω} {r : ℝ} (_hr : 0 < r) :
    ContDiffAt ℝ k cutAll r :=
  contDiffAt_const.add Real.contDiff_exp.contDiffAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
