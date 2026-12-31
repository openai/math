module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFPrepDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding

-- internal

/-! # Basic regularity of asymptotically flat data -/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData

set_option autoImplicit false

open scoped ContDiff
open AFWeight

theorem mass_profile_contDiff : ContDiff ℝ ∞ g1 := /-impl-/ by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hx : len x < 1 := by rw [h, len_zero]; exact zero_lt_one
    filter_upwards [continuous_len.continuousAt.eventually (ge_mem_nhds hx)] with y hy
    rw [g1, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy), zero_div]
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_len h).sub contDiffAt_const)).div (contDiffAt_len h) (len_ne_zero.mpr h)

variable {J : ℕ} {d : AFData}

theorem Valid.mono (h : d.Valid J) {i : ℕ} (hi : i ≤ J) : d.Valid i := /-impl-/ by
  have hu : WDom .l2 J (-3/2) d.rem 1 := RDom.const h.remMem
  have hv : WDom .l2 (J-1) (-5/2) d.data.2 1 := RDom.const h.kMem
  exact ⟨(hu.wmono hi le_rfl).has_std,
    (hv.wmono (Nat.sub_le_sub_right hi 1) le_rfl).has_std, h.pos, h.symm, h.constraints⟩

theorem Valid.hAt (h : d.Valid J) (x : X 3) :
    HAt J d.data.1 x ∧ HAt (J-1) d.data.2 x := /-impl-/ by
  refine ⟨?_, space_hAt (m := .l2) (δ := -5/2) h.kMem x⟩
  let b := fun y => (1 + 2 * d.mass * g1 y) • Mat.one 3
  have hb : ContDiff ℝ J b :=
    (contDiff_const.add (contDiff_const.mul
      (mass_profile_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)))).smul contDiff_const
  rw [show d.data.1 = d.rem + b by funext; exact (sub_add_cancel ..).symm]
  exact (space_hAt (m := .l2) (δ := -3/2) h.remMem x).add (CAt.hAt hb.contDiffAt)

theorem Valid.hOn (h : d.Valid J) {s : Set (X 3)} (hs : IsCompact s) :
    HOn J d.data.1 s ∧ HOn (J-1) d.data.2 s := /-impl-/ by
  exact ⟨hOn_of_hAt hs (fun x _ => (h.hAt x).1),
    hOn_of_hAt hs (fun x _ => (h.hAt x).2)⟩

theorem Smooth.contDiff (h : d.Smooth) :
    ContDiff ℝ ∞ d.data.1 ∧ ContDiff ℝ ∞ d.data.2 := /-impl-/ by
  rw [contDiff_iff_contDiffAt, contDiff_iff_contDiffAt]
  exact ⟨fun x => cAt_top_iff_hAt.mpr fun n => ((h n).hAt x).1,
    fun x => cAt_top_iff_hAt.mpr fun n => ((h (n+1)).hAt x).2⟩

theorem IsRef.hOn (h : d.IsRef J) :
    HOn J d.data.1 (ball 1) ∧ HOn (J-1) d.data.2 (ball 1) := /-impl-/ by
  obtain ⟨r, hr, hh, hk⟩ := h.collar
  have hs : ball 1 ⊆ ball r := fun _ hx => le_trans hx hr.le
  exact ⟨hh.mono hs, hk.mono hs⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData
