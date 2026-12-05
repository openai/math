module

public import OAI.DifferentialTopology.Handles.TrimBoundary

/-! Extending the core of a tower through an annular collar. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace HandleSites
variable (C : HandleSites) {s : ℝ}

def scaledBaseChart (s : ℝ) := C.thickenedBase ∘ radialScaling s⁻¹
def scaledAnnulus (s : ℝ) := C.scaledBaseChart s '' zeroSlice (closedUnitAnnulus s)

lemma plus_margin (d : 0<s) {x} (a : x ∈ zeroSlice (closedUnitAnnulus s)) :
  (radialScaling s⁻¹ x).1 ∈ C.puncturedPlane ∧ ‖(radialScaling s⁻¹ x).1‖ ≤ s⁻¹ := by
 rw[radialScaling_eq]
 have e :‖s⁻¹ • x.1‖ = s⁻¹ * ‖x.1‖ := by
    rw[norm_smul, Real.norm_of_nonneg (inv_pos.mpr d).le]
 change s⁻¹ • x.1 ∈ _ ∧ _
 rw[show (s⁻¹ • x.1, x.2).fst = s⁻¹ • x.1 from rfl, e]
 exact ⟨mem_of_mem_nhds (nhds_le_nhdsSet
   (show s⁻¹ • x.1 ∈ (ball 0 1)ᶜ by
     apply mem_compl; rw [mem_ball_zero_iff, e, inv_mul_lt_iff₀ d, mul_one]
     exact not_lt.mpr a.1.1) C.puncturedPlane_mem_nhds_exterior),
    by simpa using mul_le_mul_of_nonneg_left a.1.2 (inv_pos.mpr d).le⟩

lemma scaledBaseChart_diffeoOn (d : 0<s) : DiffeoOn (C.scaledBaseChart s)
    (zeroSlice (closedUnitAnnulus s)) := by
 rw [scaledBaseChart,←ScaledDisk.validScales_rescaled (inv_pos.mpr d)]
 exact (ScaledDisk.diffeoOn_extendNormal ..).join (C.diffeoOn_planeInclusion.prodMap (DiffeoOn.id ({0} : Set ℂ))) <|
    by intro x i; rw[ScaledDisk.validScales_rescaled]; exact ⟨C.puncturedPlane_subset_chart (C.plus_margin d i).1, i.2⟩

lemma scaled_entry (d : 0<s)
   {x} (h : x ∈ zeroSlice (closedUnitAnnulus s)) (k : C.scaledBaseChart s x ∈ C.zeroSection) :
     radialScaling s⁻¹ x ∈ attachingCircle := by
 have i := mem_closedUnitDisk_iff.mp ((C.planeInclusion_mem_surface_iff (C.puncturedPlane_subset_chart (C.plus_margin d h).1)).mp k.1)
 rw [radialScaling_eq] at i
 exact attachingCircle_iff.mpr ⟨i.antisymm
    (by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr d).le,
             le_inv_mul_iff₀ d, mul_one]; exact h.1.1), h.2⟩

lemma full_zeroSectionOver (d : 0<s) (e : s ≤ 1) :
   C.zeroSectionOver (closedDisk s⁻¹) = C.zeroSection ∪ C.scaledAnnulus s := by
 apply Subset.antisymm
 · rintro ⟨z, y⟩ ⟨(⟨v, ⟨m, j⟩, rfl⟩|u), rfl⟩
   · rcases le_total ‖v‖ 1 with q|q
     · exact Or.inl ⟨C.plane_mem_surface ⟨mem_closedUnitDisk_iff.mpr q, j⟩, rfl⟩
     right
     exact ⟨radialScaling s (v, 0), ⟨⟨(by
       rw[radialScaling_eq, norm_smul, Real.norm_of_nonneg d.le]; simpa using mul_le_mul_of_nonneg_left q d.le),
       (by rw [radialScaling_eq, norm_smul, Real.norm_of_nonneg d.le];
           simpa [d.ne'] using mul_le_mul_of_nonneg_left (closedDisk_mem.mp m) d.le)⟩, rfl⟩,
       by rw[scaledBaseChart, comp_apply, radialScaling_linv d.ne']; rfl⟩
   exact Or.inl ⟨Or.inr u, rfl⟩

 apply union_subset
 · unfold zeroSectionOver zeroSection surfaceOver surface puncturedDisk
   exact prod_mono (union_subset_union (image_mono
      (inter_subset_inter_left _ (closedBall_subset_closedBall ((one_le_inv₀ d).mpr e)))) .rfl) .rfl
 rintro _ ⟨x, i, rfl⟩
 exact ⟨Or.inl ⟨_, ⟨closedDisk_mem.mpr (C.plus_margin d i).2, (C.plus_margin d i).1⟩, rfl⟩, i.2⟩

end HandleSites

namespace FramedSurface
variable {t : FramedSurface} {f : ambientSelfMap} {s : ℝ}

lemma pattern_ext
   (d : 0<s) (e : s ≤ 1)
   (c : DiffeoOn f (zeroSlice (closedUnitAnnulus s))) (u : HasNullFrameLoop f)
   (q : SameBoundaryGerm t.attachingBoundary.chart (f ∘ radialScaling s))
   (k : Disjoint t.interiorImage (boundaryAnnulus f s)) :
   ∃ w, t.LocalSheetModel (ScaledDisk.centered (inv_pos.mpr d)) f (t.image ∪ boundaryAnnulus f s) w := by
 obtain ⟨r, p⟩ := MatchesGerms.exists_matching_germs (t.sites.scaledBaseChart_diffeoOn d) (isCompact_zeroSlice (isCompact_closedAnnulus _)) f

 obtain ⟨w, m, a⟩ := glue_germs t.sites.isCompact_zeroSection ((isCompact_zeroSlice (isCompact_closedAnnulus _)).image_of_continuousOn
      (t.sites.scaledBaseChart_diffeoOn d).cont)
    (show ∀x∈t.sites.zeroSection ∩ t.sites.scaledAnnulus s,t.chart=ᶠ[𝓝 x] r by
      rintro _ ⟨i, y, v, rfl⟩
      apply LocalDiffeoAt.eventuallyEq_of_comp_localDiffeoAt ((t.sites.scaledBaseChart_diffeoOn d).localDiffeoAt _ v)
      have b := q.compactOpenNhds (t.sites.scaled_entry d v i)
      have n: t.attachingBoundary.chart ∘ radialScaling s⁻¹ =ᶠ[𝓝 y] f:=
        (b.comp_tendsto (radialScaling s⁻¹).continuous.continuousAt).trans
          (Eventually.of_forall <| fun x => congrArg f (radialScaling_rinv d.ne' x))
      exact n.trans (p y v).symm)
 have j := p.of_eventuallyEq (t.sites.scaledBaseChart_diffeoOn d) a

 have z :
    DiffeoOn w (t.sites.scaledAnnulus s ∪ ⋃i ∈ (univ : Set Unit), t.sites.zeroSection) := by

    refine diffeoOn_clusters (M := fun _ => t.interiorImage) (j.diffeoOn (t.sites.scaledBaseChart_diffeoOn d) c)
      (fun _ _ => t.diffeoOn.congrNear (fun _ i => m.filter_mono <| nhds_le_nhdsSet i))
      (fun _ _ =>?_)
      (fun i _ y _ d => (d (Subsingleton.elim ..)).elim)
      (fun _ _ => by rw[HandleSites.scaledAnnulus, j.image_eq]; exact k.symm)
    rintro x ⟨i, n⟩
    rw[(m.filter_mono (nhds_le_nhdsSet i)).eq_of_nhds]
    refine ⟨t.image_eq ▸ mem_image_of_mem _ i,?_⟩
    rintro ⟨y, p, h⟩
    have b := t.diffeoOn.injOn (t.sites.thickenedBase_mapsTo_zeroSection p) i h
    apply n
    exact ⟨radialScaling s y, mem_trimmedDisk d e p, by rw [HandleSites.scaledBaseChart, comp_apply, radialScaling_linv d.ne']; exact b⟩

 refine ⟨w,?_,?_, u,?_,?_,?_⟩
 · intro p h x n
   rw [ScaledDisk.openDisk, ScaledDisk.mem_image_iff]
   have L := t.sites.norm_lt_one_on_doubleDisk h n
   simp [ScaledDisk.centered, ScaledDisk.inverse, ScaledDisk.parametrize, abs_of_pos d]
   exact (mul_lt_mul_of_pos_left L d).trans_le (by simpa using e)
 · rw [ScaledDisk.closedDisk_centered, t.sites.full_zeroSectionOver d e, union_comm]
   simpa [iUnion_const] using z
 · rw[ScaledDisk.validScales_rescaled]; apply eventually_nhdsSet_iff_forall.mpr
   intro x h
   exact j _ (zeroSlice_mono (unitCircleSet_closedAnnulus e) (zeroSlice_unitCircleSet.symm ▸ h))
 · exact fun x y => m.filter_mono (nhds_le_nhdsSet
     (show (x, 0) ∈ t.sites.zeroSection from ⟨(t.sites.axisCircles_subset_interior y).1, rfl⟩))
 rw [ScaledDisk.closedDisk_centered, t.sites.full_zeroSectionOver d e, image_union, HandleSites.scaledAnnulus,
    EqOn.image_eq (show EqOn w t.chart t.sites.zeroSection from
       fun _ i => (m.filter_mono <| nhds_le_nhdsSet i).eq_of_nhds),
    j.image_eq,←t.image_eq]
 rfl
end FramedSurface

namespace Tower
lemma Admissible.expand
    {s : ℝ} {x : Tower} {f : ambientSelfMap}
    (d : 0<s) (e : s ≤ 1)
    (c : DiffeoOn f (zeroSlice (closedUnitAnnulus s))) (u : HasNullFrameLoop f)
    (a : x.Admissible) (b :¬x.IsTerminal)
    (q : SameBoundaryGerm x.attachingBoundary.chart (f ∘ radialScaling s))
    (k : Disjoint x.interiorSupport (boundaryAnnulus f s)) :
    ∃ y : Tower, y.Admissible ∧ y.BoundaryRestriction x f s ∧ x.PreservesLevels y := by
 cases x with
 | terminal => exact (b (by simp[IsTerminal])).elim
 | attach r h =>
   obtain ⟨w, p⟩ := FramedSurface.pattern_ext (t := r.surface) d e c u q
     (k.mono_left (sdiff_subset_sdiff_left
       (show r.surface.image ⊆ (attach r h).support from r.body.trans (stage h))))
   obtain ⟨y, v, l, g, z⟩ := replace_stage_pattern r h a p
     (disjoint_union_left.mpr ⟨dis_upperStages r h a, (k.mono_left (upperStages_interiorSupport r h a)).symm⟩)
   exact ⟨y, v, ⟨d, e, c, l, q,
     by rw[g,←use_image r h a, before, before, union_right_comm], k⟩, z⟩

namespace BoundaryRestriction
variable {s : ℝ} {x y : Tower} {f : ambientSelfMap}
lemma base (a : BoundaryRestriction x y f s) : x.attachingBoundary.support ⊆ boundaryAnnulus f s := by
 rw[FramedCircle.support, a.initialBoundary.image_attachingCircle_eq]; exact image_mono (zeroSlice_unitCircleSet ▸ zeroSlice_mono (unitCircleSet_closedAnnulus a.le_one))
lemma boundary_subset_annulus (a : BoundaryRestriction x y f s) : y.attachingBoundary.support ⊆ boundaryAnnulus f s := by
 rw[FramedCircle.support, a.finalBoundary.image_attachingCircle_eq, image_comp]
 exact image_mono (image_subset_iff.mpr (mem_trimmedDisk a.pos a.le_one))

lemma support_subset (a : BoundaryRestriction x y f s) : y.support ⊆ x.support :=
    a.union_eq.symm ▸ subset_union_left
lemma collar_subset (a : BoundaryRestriction x y f s) : boundaryAnnulus f s ⊆ x.support :=
    a.union_eq.symm ▸ subset_union_right
lemma edge_disj (a : BoundaryRestriction x y f s) (h : s<1) :
    Disjoint y.attachingBoundary.support x.attachingBoundary.support := by
 apply disjoint_left.mpr
 rintro _ ⟨u, m, rfl⟩ ⟨v, k, b⟩
 have p := a.diffeoOn.injOn (mem_trimmedDisk a.pos a.le_one m)
     (zeroSlice_mono (unitCircleSet_closedAnnulus a.le_one) (zeroSlice_unitCircleSet.symm ▸ k)
      ) (((a.finalBoundary.eqOn_attachingCircle m).symm.trans b.symm).trans (a.initialBoundary.eqOn_attachingCircle k))
 have c := attachingCircle_iff.mp k
 rw[←p, radialScaling_eq, norm_smul, (attachingCircle_iff.mp m).1, mul_one, Real.norm_of_nonneg a.pos.le] at c
 exact h.ne c.1

lemma enters (a : BoundaryRestriction x y f s) (h : s<1) :
    y.support ⊆ x.interiorSupport := by
 refine subset_sdiff.mpr ⟨a.support_subset,?_⟩
 rw[y.support_eq_union, disjoint_union_left]
 exact ⟨a.disjoint.mono_right a.base, a.edge_disj h⟩

lemma interiorSupport_chart (a : BoundaryRestriction x y f s) :
   x.interiorSupport = y.interiorSupport ∪ f '' (zeroSlice (closedUnitAnnulus s) \ attachingCircle) := by
 have i : attachingCircle ⊆ zeroSlice (closedUnitAnnulus s) := zeroSlice_unitCircleSet ▸ zeroSlice_mono (unitCircleSet_closedAnnulus a.le_one)
 have d := a.union_eq.trans (show _ = y.interiorSupport ∪ boundaryAnnulus f s by
     nth_rw 1 [y.support_eq_union]
     rw[union_assoc, union_eq_self_of_subset_left a.boundary_subset_annulus])
 rw[a.diffeoOn.injOn.image_sdiff_subset i,←a.initialBoundary.image_attachingCircle_eq]
 change _ = y.interiorSupport ∪ (boundaryAnnulus f s\x.attachingBoundary.support)
 rw[interiorSupport, d, union_sdiff_distrib, sdiff_eq_left.mpr (a.disjoint.mono_right a.base)]

end BoundaryRestriction

end Tower

end DifferentialTopology.Handles

end

end

end OAI
