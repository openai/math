module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Shared
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Geometry of finite cylinder boxes
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Box

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Range of x. -/
abbrev depths (w : Wing) (b : Box) := uIcc w.base b.stop

namespace Ok
variable {w : Wing} {b : Box} {x : ℝ}

theorem past_depths (h : b.Ok .past) : b.depths .past = Icc 0 b.stop :=
  uIcc_of_le h.1.le

theorem future_depths (h : b.Ok .future) : b.depths .future = Icc b.stop 1 :=
  uIcc_of_ge (h.2.2.1 rfl).le

theorem base_ne (h : b.Ok w) : w.base ≠ b.stop := by
  cases w with
  | past => exact h.1.ne
  | future => exact (h.2.2.1 rfl).ne'

theorem future_pos (h : b.Ok .future) (hx : x ∈ b.depths .future) : 0 < x :=
  h.1.trans_le (h.future_depths ▸ hx).1

theorem depth_mem (h : b.Ok w) (hx : x ∈ b.depths w) :
    x ∈ Icc (0 : ℝ) (7/5) := by
  cases w with
  | past =>
    rw [h.past_depths] at hx
    exact ⟨hx.1, hx.2.trans (h.2.1 rfl)⟩
  | future =>
    rw [h.future_depths] at hx
    exact ⟨h.1.le.trans hx.1, hx.2.trans (by norm_num)⟩

theorem right_lower (h : b.Ok w) (hx : x ∈ b.depths w) :
    b.lo + 1 ≤ b.right w x := by
  cases w with
  | past => exact h.2.2.2
  | future =>
    rw [h.future_depths] at hx
    exact h.2.2.2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log h.1 hx.1) (by norm_num)) _)

theorem right_gt (h : b.Ok w) (hx : x ∈ b.depths w) : b.lo < b.right w x :=
  (lt_add_one _).trans_le (h.right_lower hx)

theorem right_cd {n : ℕ∞ω} (h : b.Ok w) (hx : x ∈ b.depths w) :
    ContDiffAt ℝ n (b.right w) x := by
  cases w with
  | past => exact contDiffAt_const (c := b.hi+0)
  | future =>
    exact contDiffAt_const.add
      (contDiffAt_const.mul (contDiffAt_id.log (h.future_pos hx).ne'))

private theorem concave (h : b.Ok w) :
    ConcaveOn ℝ (b.depths w) (b.right w) := by
  have hc : Convex ℝ (b.depths w) := convex_uIcc ..
  cases w with
  | past => exact concaveOn_const (b.hi+0) hc
  | future =>
    exact (concaveOn_const b.hi hc).add
      ((strictConcaveOn_log_Ioi.concaveOn.subset (fun _ => h.future_pos) hc).smul
        (by norm_num : (0:ℝ) ≤ 10))

theorem uniqueDiff (h : b.Ok w) : UniqueDiffOn ℝ {p | b.Within w p} := by
  let s := {p : Pt | p.x ∈ b.depths w ∧ p.t ∈ Icc b.lo (b.right w p.x)}
  have he : {p | b.Within w p} = s ∩ {p | p.q ≠ 0} := Set.ext fun _ => and_assoc.symm
  rw [he]
  apply UniqueDiffOn.inter _ (isOpen_ne_fun continuous_snd continuous_const)
  apply uniqueDiffOn_convex
  · intro p hp r hr a c ha hc hac
    have hk := h.concave
    refine ⟨hk.1 hp.1 hr.1 ha hc hac, convex_Ici b.lo hp.2.1 hr.2.1 ha hc hac, ?_⟩
    refine (add_le_add (smul_le_smul_of_nonneg_left hp.2.2 ha)
      (smul_le_smul_of_nonneg_left hr.2.2 hc)).trans (hk.2 hp.1 hr.1 ha hc hac)
  · let t := (Icc b.lo (b.lo+1) ×ˢ b.depths w) ×ˢ (univ : Set AP.Q)
    have ht : t ⊆ s := fun p hp =>
      ⟨hp.1.2, hp.1.1.1, hp.1.1.2.trans (h.right_lower hp.1.2)⟩
    refine Set.Nonempty.mono (interior_mono ht) ?_
    unfold t depths uIcc
    rw [interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc, interior_univ]
    exact ((nonempty_Ioo.mpr (lt_add_one _)).prod
      (nonempty_uIoo.mpr h.base_ne)).prod univ_nonempty

theorem shrink (h : b.Ok w) (hx : x ∈ b.depths w) (hne : x ≠ w.base) :
    Box.Ok w {b with stop := x} := by
  have hr := h.right_lower hx
  cases w with
  | past =>
    have hd := h.depth_mem hx
    exact ⟨hd.1.lt_of_ne (Ne.symm hne), fun _ => hd.2, nofun, hr⟩
  | future =>
    have hp := h.future_pos hx
    rw [h.future_depths] at hx
    exact ⟨hp, nofun, fun _ => hx.2.lt_of_ne hne, hr⟩

end Ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Box
