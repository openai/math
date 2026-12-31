module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Picard

/-!
# Changing the offset in a contraction solve

To absorb a solution into the component obtained by the solve, run
the contraction also with small offsets in near-kernel directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Render.ModuleShortcut
open Cyl Set Filter

open Stat.D.Page

local notation "N" => Freq.N

abbrev slide (f : Form) (z : Y) : Form := { f with offset := z }

theorem defect_slide [Freq] {C : Hy Calendar} {t : Tune} {p : Hy Proposal}
    {pipe : Hy Pipe} {D : Hy Page} (f : Hy Form) {i : ℕ} {y z : Hy Y}
    (h : Page.Good C t p pipe D (slide f 0) i)
    (hy : BudgetY C t D.d i y) (hz : Ev ((yG N C t.beta D.d i).mem z)) :
    Ev ((slide f z).defect D y = (slide f 0).defect D y + f.matrix D y z) := by
  filter_upwards [h.linear h.level le_rfl, hy.mem, hz, (h.split hy).mem] with _ hl hy hz hs
  have e := hl y _ _ (yG_valid.add_mem hy hs) hz
  change f.vac _ _ y - (slide f 0).matrix D y (y + (slide f z).split D y) = _
  rw [show y + (slide f z).split D y = y + (slide f 0).split D y - z by
    simp [Form.split, add_sub_assoc], e]
  exact sub_sub_eq_add_sub .. |>.trans (add_sub_right_comm ..)

/-- Shift the contraction by a small offset almost in the kernel
of the model (it suffices to check this at one input). -/
class PillarAPI : Prop where
  seat [Freq] [Later] {C : Hy Calendar} {t : Tune} {p : Hy Proposal}
      {pipe : Hy Pipe} {D : Hy Page} {f : Hy Form} {i : ℕ} {y z : Hy Y} :
    Page.Good C t p pipe D (slide f 0) i →
    BudgetY C t D.d i y → i < t.k →
    (z ≲g[subpow, yG N C t.beta D.d (i+1)] stipend N t) →
    (f.matrix D y z ≲g[subpow, forceG N C.α i] stipend N t) →
    Page.Good C t p pipe D (slide f z) i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum
