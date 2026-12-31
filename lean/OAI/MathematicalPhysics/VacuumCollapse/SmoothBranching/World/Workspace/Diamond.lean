module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.Pre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI

/-!
# Diamond compactness across the fold

The predictable region **including** its part of Scri has compact causal
diamonds between compact sets. Among other things, this gives a route
to the first-arrival compactness of An and Ij1.2.

Idea:

* In the workspace, paths starting in a compact set and reaching Upper
  must, if entering it from below, do so through a compact set on the fold.
  Indeed, they do so through the compact E top or via a bounded excursion
  in Past.
* In Upper potential diamond points are thus covered by a compact diamond
  of Upper itself, using sweep and strong causality. This whole upper diamond
  is in pre because of the past-set property.
* Trim the Upper parts of paths. The remaining part of the diamond
  is then covered using ordinary physical Cauchy theory.

Nothing here requires past excursions from Scri to lie in compact sets absent
another bound like this entry control (compare the discussion of the gate
for first arrival). Nor are we assuming global hyperbolicity of W.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace

set_option autoImplicit false

open Lor Set

variable {w : Workspace} {K : Set w.N}

namespace Good

variable (hw : w.Good)
include hw

public theorem E_top_compact : IsCompact (w.E ∩ w.Upper) := by
  convert hw.ebox.isCompact (isCompact_singleton (x := (0 : ℝ))) using 1
  ext x
  exact and_congr_right fun hx => hw.upper_iff hx

variable [LimitAPI]

public theorem upper_future_compact (hk : IsCompact K) (hu : K ⊆ w.Upper) :
    IsCompact (w.h.future w.Upper K) :=
  (hw.good.mono (subset_univ _)).isCompact_future_of_no_ray hw.closed_upper.isLocallyClosed
    hk hu (fun γ h => (hw.upper_noRay γ h).elim)

variable [PathTheory]

public theorem upper_gh : w.h.GH w.Upper :=
  (hw.strong.mono w.upper_W).gh_of_precompact (hw.good.mono (subset_univ _))
    fun _ hk hu => ⟨_, hw.upper_future_compact hk hu, future_subset, inter_subset_left⟩

omit [PathTheory] in
private theorem intercept (hk : IsCompact K) :
    ∃ S, IsCompact S ∧ S ⊆ w.Upper ∧
      w.h.future w.W K ∩ w.Upper ⊆ w.h.future w.Upper S := by
  let P := w.h.future w.Past (K ∩ w.Past)
  have hp : IsCompact P :=
    (hw.good.mono (subset_univ _)).isCompact_future_of_no_ray hw.closed_past.isLocallyClosed
      (hk.inter_right hw.closed_past) inter_subset_right (fun γ h => (hw.past_noRay γ h).elim)
  refine ⟨_, ((hk.union hp).inter_right hw.closed_upper).union hw.E_top_compact,
    union_subset inter_subset_right inter_subset_right, ?_⟩
  rintro y ⟨⟨x, hx, hxy⟩, hy⟩
  rcases le_total 0 (w.fold x) with hz | hz
  · have hu : x ∈ w.Upper := ⟨hxy.left_mem, hz⟩
    exact ⟨x, .inl ⟨.inl hx, hu⟩, hw.convex_upper.causal hxy hu hy⟩
  obtain ⟨z, he, hxz, hzy⟩ := hw.fold_crossing.split hxy hz hy.2
  have hu : z ∈ w.Upper := ⟨hxz.right_mem, he.ge⟩
  refine ⟨z, ?_, hw.convex_upper.causal hzy hu hy⟩
  rcases hw.mem_e_union.mpr ⟨hu.1, hw.ring_of_upper hu, he.le⟩ with he | hl
  · exact .inr ⟨he, hu⟩

  · have hp' := hw.past hxz hl.1
    exact .inl ⟨.inr ⟨x, ⟨hx, hp'⟩, hw.convex_past.causal hxz hp' hl.1⟩, hu⟩

end Good

namespace Pre

variable [PathTheory] [LimitAPI] {B : Set w.N} (hb : w.Pre B) (hw : w.Good)
include hb hw

private theorem upper_bound (hk : IsCompact K) (hB : K ⊆ B) :
    ∃ C, IsCompact C ∧ C ⊆ B ∧
      (w.h.future w.W K ∩ w.h.past w.W K) ∩ w.Upper ⊆ C := by
  obtain ⟨S, hc, hs, hi⟩ := hw.intercept hk
  refine ⟨_, hw.upper_gh.diamond hc hs (hk.inter_right hw.closed_upper)
    inter_subset_right, ?_, ?_⟩
  · rintro x ⟨-, y, hy, hxy⟩
    exact hb.pastSet (hxy.mono w.upper_W) (hB hy.1)
  · rintro x ⟨⟨hf, y, hy, hxy⟩, hx⟩
    have hu := hw.upper hxy hx
    exact ⟨hi ⟨hf, hx⟩, y, ⟨hy, hu⟩, hw.convex_upper.causal hxy hx hu⟩

/-- Global hyperbolicity of completed pre. -/
public theorem gh (hc : w.h.Cauchy (B ∩ w.P) (range w.σ)) : w.h.GH B := by
  have hg := hc.gh (hw.good.mono (subset_univ _)) (hb.open_M hw)
  have sub := hb.subset_W hw
  apply (hw.strong.mono sub).gh_of_precompact (hw.good.mono (subset_univ _))
  intro K hk hB
  obtain ⟨C, hC, hCB, upper⟩ := hb.upper_bound hw hk hB
  -- The remaining (lower) part of the diamond may have to end on the fold in C.
  let L := {x ∈ w.W | w.fold x ≤ 0}
  have hl : IsClosed L :=
    hw.fold_cut.continuousOn.preimage_isClosed_of_isClosed hw.closed_W isClosed_Iic
  have phys : B ∩ L ⊆ B ∩ w.P := by
    rintro x ⟨hb', hx, hf⟩
    refine ⟨hb', ?_⟩
    rcases le_total (w.ring x) 0 with hr | hr
    · exact (hw.past_or_I hx hr).elim (fun h => hw.past_subset h) (fun h => hw.i_subset h)
    rcases hw.mem_e_union.mpr ⟨hx, hr, hf⟩ with he | hleg
    · exact hw.e_phys ⟨he, hb.subset hb'⟩
    · exact hw.past_subset hleg.1
  have pk : K ∩ L ⊆ B ∩ w.P := fun _ hx => phys ⟨hB hx.1, hx.2⟩
  have endpt : (K ∪ C) ∩ L ⊆ B ∩ w.P := fun _ hx => phys ⟨union_subset hB hCB hx.1, hx.2⟩
  have low := hg.diamond (hk.inter_right hl) pk ((hk.union hC).inter_right hl) endpt
  refine ⟨_, hC.union low, union_subset hCB (fun _ hx => (future_subset hx.1).1), ?_⟩
  rintro z ⟨⟨x, hx, hxz⟩, y, hy, hzy⟩
  replace hxz := hxz.mono sub
  replace hzy := hzy.mono sub
  rcases le_total 0 (w.fold z) with hz | hz
  · exact .inl (upper ⟨⟨⟨x, hx, hxz⟩, y, hy, hzy⟩, hxz.right_mem, hz⟩)
  -- Trim the final Upper part at a point p.
  obtain ⟨p, hp, hzp⟩ : ∃ p ∈ (K ∪ C) ∩ L, w.h.Causal w.W z p := by
    rcases le_total (w.fold y) 0 with hf | hf
    · exact ⟨y, ⟨.inl hy, hzy.right_mem, hf⟩, hzy⟩
    obtain ⟨p, hp, hzp, hpy⟩ := hw.fold_crossing.split hzy hz hf
    have mem := upper ⟨⟨⟨x, hx, hxz.trans hzp⟩, y, hy, hpy⟩, hpy.left_mem, hp.ge⟩
    exact ⟨p, ⟨.inr mem, hpy.left_mem, hp.le⟩, hzp⟩
  have hxp := hb.pastSet_M hw
  exact .inr ⟨⟨x, ⟨hx, hxz.left_mem, hw.fold_crossing.past_nonpos hxz hz⟩,
    hxp.causal hxz (hxp hzp (endpt hp))⟩, p, hp, hxp.causal hzp (endpt hp)⟩

end Pre

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace
