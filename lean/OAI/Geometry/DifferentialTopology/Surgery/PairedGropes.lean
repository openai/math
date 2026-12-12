import OAI.Geometry.DifferentialTopology.Surgery.ExtendingCaps
import OAI.Geometry.DifferentialTopology.Surgery.GropeReplacement

/-!
Trim and rescale root collars while preserving the stage sequence. Compare fillings for two disjoint
capped gropes.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def collarAnnulus(f : ChartMap) (s : ℝ) := f '' zeroSection (closedAnnulus s)

structure Grope.TrimsRoot (x y : Grope) (f : ChartMap) (s : ℝ) : Prop where
   pos : 0 < s
   le_one : s ≤ 1
   regular : InjectiveRegularOn f (zeroSection (closedAnnulus s))
   initial : AgreesNearCircle x.root.chart f
   final_eq : AgreesNearCircle y.root.chart (f ∘ scaleBase s)
   support_eq : x.support = y.support ∪ collarAnnulus f s
   disjoint : Disjoint y.offRoot (collarAnnulus f s)

variable {s : ℝ}

def DiskPatch.centered (d : 0 < s) : DiskPatch := ⟨0, s, d⟩

lemma DiskPatch.thickMap_scaleBase (d : 0 < s) : (centered d).thickMap = scaleBase s := by
  ext x <;> simp [thickMap, chart, centered, scaleBase_eq]

lemma DiskPatch.complexDisk_closedDisk(d : 0 < s) : (centered d).closedDisk = complexDisk s := by
  ext x
  rw[closedDisk, mem_image, mem_closedUnitDisk, complexDisk_mem]
  simp [inverse, chart, centered, abs_of_pos d]
  rw[inv_mul_le_iff₀ d, mul_one]

lemma scaled_circle_in_annulus (d : 0 < s) (u : s ≤ 1) :
   MapsTo (scaleBase s) rootCircle (zeroSection (closedAnnulus s)) := by
   rintro _ ⟨x, rfl⟩
   exact scaledCircle_zeroSection ⟨le_rfl, u⟩ d.le _

lemma small_line (d : 0 < s) {x : ComplexPlanePair} (m : x ∈ zeroSection (closedAnnulus s))
    (n : ‖x.1‖ ≤ s) : x ∈ scaleBase s '' rootCircle := by
 refine ⟨scaleBase s⁻¹ x, rootCircle_iff.mpr ⟨?_, m.2⟩, scaleBase_rinv d.ne' _⟩
 rw[scaleBase_eq]
 rw[norm_smul, Real.norm_of_nonneg (inv_pos.mpr d).le,
      n.antisymm m.1.1, inv_mul_cancel₀ d.ne']

namespace PuncturedDisk
variable (C : PuncturedDisk)

lemma closedExterior_sub(h : s ≤ 1) : C.thickRegion (complexDisk s) ⊆ C.zeroSection :=
   prod_mono (union_subset_union_left _ (image_mono (inter_subset_inter_left _
     (closedBall_subset_closedBall h)))) .rfl

lemma standardCrossing_avoids_seams :
   ∀ᶠs in 𝓝 (1 : ℝ), ∀z ∈ closedAnnulus s, z ∈ C.planarRegion ∧ C.planarChart z ∉
     C.torusRegion := by
   apply closedAnnulus_close
   intro x i
   have n : C.planarChart x ∉ C.torusRegion := by
     intro t
     obtain ⟨p, u, d, v, e⟩ := mem_iUnion₂.mp t
     exact C.torusChart_Boundary u (puncturedTorus_sub v) ⟨_, i, e.symm⟩

   have e := nhds_le_nhdsSet
      (show x ∈ (ball 0 1)ᶜ from fun q => (mem_ball_zero_iff.mp q).ne (mem_unitCircleSet.mp i))
      C.near_unitCircleSet
   filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e,
      (C.regular_planarChart.smoothAt _ (C.planarRegion_subset (C.planarRegion_side i))).cont.continuousWithinAt
         (s := closedUnitDisk) (C.isCompact_torusRegion.isClosed.isOpen_compl.mem_nhds n)] with y a b e using ⟨⟨a, b⟩, e⟩

lemma radius_le
   (m : ∀z ∈ closedAnnulus s, z ∈ C.planarRegion ∧ C.planarChart z ∉ C.torusRegion)
   {z : ℂ}(a : z ∈ closedAnnulus s)(v : C.planarChart z ∈ C.regionOver (complexDisk s)) : ‖z‖ ≤
     s := by
   rcases v with ⟨y,⟨i,h⟩,w⟩|e
   · exact C.regular_planarChart.inj (C.closedPlane_subset h) (C.planarRegion_subset (m z a).1) w ▸
       complexDisk_mem.mp i
   exact ((m z a).2 e).elim

lemma covers_annulus {y : C.Surface × ℂ} (v : y ∈ C.zeroSection) :
     y ∈ C.thickRegion (complexDisk s) ∨ ∃x ∈ Surgery.zeroSection (closedAnnulus s), C.entrance x =
       y := by
 obtain ⟨u, r⟩ := v
 rcases u with ⟨z,h,b⟩|t
 · rcases le_total ‖z‖ s with e|e
   · exact Or.inl ⟨Or.inl ⟨_, ⟨complexDisk_mem.mpr e, h.2⟩, b⟩, r⟩
   exact Or.inr ⟨(z, 0), ⟨⟨e, mem_closedUnitDisk.mp h.1⟩, rfl⟩, Prod.ext b r.symm⟩

 exact Or.inl ⟨Or.inr t, r⟩

end PuncturedDisk
namespace Grope
variable {m : StageKind} {r : GropeStage m} {h : r.FreeTip→Grope} {f : ChartMap}

def PreservesStages(x y : Grope) : Prop := ∀l, x.HasStages l→ y.HasStages l

private lemma shrink
   (u : (attach r h).Embedded)
   (v : AgreesNearCircle r.surface.root.chart f)
   (d : 0 < s)(l : s ≤ 1)
   (c : r.surface.base.ContainsPatches (DiskPatch.centered d))
   (e : ∀z ∈ closedAnnulus s, z ∈ r.surface.base.planarRegion ∧ r.surface.base.planarChart z ∉
       r.surface.base.torusRegion)
   (n : ∀x ∈ zeroSection (closedAnnulus s), r.surface.root.chart=ᶠ[𝓝 x] f) :
   ∃y : Grope, y.Embedded ∧ (attach r h).TrimsRoot y f s ∧ (attach r h).PreservesStages y := by
 let A := r.surface.chart '' r.surface.base.thickRegion (complexDisk s)
 have a : A ⊆ r.surface.support := by
    rw[r.surface.support_eq]; exact image_mono (r.surface.base.closedExterior_sub l)
 let K := zeroSection (closedAnnulus s)
 have i : K ⊆ zeroSection r.surface.base.planarRegion := zeroSection_mono fun _ x => (e _ x).1
 have stamp : InjectiveRegularOn f K :=
   (((r.surface.base.entrance_injectiveRegularOn.mono i).compWith r.surface.regular
      (r.surface.base.entrance_maps.mono_left i))).congr (fun z h => (n z h).symm)
 have p : r.surface.LocalReplacement (DiskPatch.centered d) (f∘scaleBase s) A r.surface.chart := by

    refine ⟨c, DiskPatch.complexDisk_closedDisk d ▸ r.surface.regular.mono
        (r.surface.base.closedExterior_sub l),
      ((v.sym).left_untwisted.of_regular_scaled d l stamp.regularAt), ?_, fun _ _ => EventuallyEq.rfl,
      by rw[DiskPatch.complexDisk_closedDisk]⟩
    rw[DiskPatch.thickMap_scaleBase]; apply eventually_nhdsSet_iff_forall.mpr
    exact fun x h => (n _ (scaled_circle_in_annulus d l h)).comp_tendsto
      (scaleBase s).continuous.continuousAt

 obtain ⟨y, b, w, o, r'⟩ := repattern r h u p ((dis_attachedSupport r h u).mono_left a)
 rw[replacedSupport_eq] at o
 have maps : MapsTo f K r.surface.support := by
   rw[r.surface.support_eq]
   exact fun _ x => ⟨_, r.surface.base.entrance_maps (i x), (n _ x).eq_of_nhds⟩
 refine ⟨y, b, ⟨d, l, stamp, v, w, ?_, ?_⟩, r'⟩
 · rw[o, ←replace_support r h u, replacedSupport_eq]
   apply Subset.antisymm
   · apply union_subset _ (fun _ i => Or.inl (Or.inr i))
     rw[r.surface.support_eq]
     rintro _ ⟨x, s₁, rfl⟩
     rcases r.surface.base.covers_annulus (s:=s) s₁ with t|⟨y,m,rfl⟩
     · exact Or.inl <| Or.inl <| mem_image_of_mem _ t
     exact Or.inr ⟨_, m, (n _ m).eq_of_nhds.symm⟩
   exact union_subset (union_subset_union a Subset.rfl)
      (by rintro _ ⟨_, w, rfl⟩;exact Or.inl (maps w))

 apply disjoint_left.mpr
 rintro _ ⟨k, z⟩ ⟨x, m, rfl⟩
 rw[o] at k
 rcases k with ⟨v,p,h⟩|a
 · have t :=
     r.surface.regular.inj (r.surface.base.closedExterior_sub l p) (r.surface.base.entrance_maps
         (i m))
       (h.trans (n _ m).eq_of_nhds.symm)
   subst v
   have d' := r.surface.base.radius_le e m.1 p.1
   obtain ⟨u, h₂, rfl⟩ := small_line d m d'
   exact z ⟨_, h₂, w.eqOn h₂⟩
 exact disjoint_left.mp (dis_attachedSupport r h u) (maps m) a

def IsLeaf(x : Grope) : Prop := x.HasStages []

lemma Embedded.trimsRoot {x : Grope} (a : x.Embedded) (b:¬x.IsLeaf)
    (h : AgreesNearCircle x.root.chart f) :
  ∀ᶠs in 𝓝[<] (1 : ℝ), ∃y : Grope, y.Embedded ∧ x.TrimsRoot y f s ∧ x.PreservesStages y := by
 cases x with
 | leaf g=>exact False.elim (b (by simp [IsLeaf]))
 | attach r d=>
    have n :
      ∀ᶠs in 𝓝 (1 : ℝ), ∀x ∈ zeroSection (closedAnnulus s), r.surface.root.chart=ᶠ[𝓝 x]f := by
        apply zeroSection_close
        erw[mem_nhdsSet_iff_forall]
        intro x i
        exact eventually_eventually_nhds.mpr (h.eventuallyEq_at i)
    filter_upwards [r.surface.base.containsPatches_near.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin,
      r.surface.base.standardCrossing_avoids_seams.filter_mono nhdsWithin_le_nhds,
      n.filter_mono nhdsWithin_le_nhds]
    with z u (d : z < 1) e p
    exact shrink a h u.1 d.le (u.2 u.1) e p

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace PuncturedDisk
variable (C : PuncturedDisk) {s : ℝ}

def rescaledEntrance (s : ℝ) := C.entrance ∘ scaleBase s⁻¹

def rootAnnulus (s : ℝ) := C.rescaledEntrance s '' Surgery.zeroSection (closedAnnulus s)

lemma scaled_mem (d : 0 < s) {x} (a : x ∈ Surgery.zeroSection (closedAnnulus s)) :
  (scaleBase s⁻¹ x).1 ∈ C.closedPlane ∧ ‖(scaleBase s⁻¹ x).1‖ ≤ s⁻¹ := by
 rw[scaleBase_eq]
 have e : ‖s⁻¹ • x.1‖ = s⁻¹ * ‖x.1‖ := by
    rw[norm_smul, Real.norm_of_nonneg (inv_pos.mpr d).le]
 change s⁻¹ • x.1 ∈ _ ∧ _
 rw[show (s⁻¹ • x.1, x.2).fst = s⁻¹ • x.1 from rfl, e]
 exact ⟨mem_of_mem_nhds (nhds_le_nhdsSet
   (show s⁻¹ • x.1 ∈ (ball 0 1)ᶜ by
     apply mem_compl; rw [mem_ball_zero_iff, e, inv_mul_lt_iff₀ d, mul_one]
     exact not_lt.mpr a.1.1) C.near_unitCircleSet),
    by simpa using mul_le_mul_of_nonneg_left a.1.2 (inv_pos.mpr d).le⟩

lemma rescaledEntrance_injectiveRegularOn (d : 0 < s) :
    InjectiveRegularOn (C.rescaledEntrance s) (Surgery.zeroSection (closedAnnulus s)) := by
 rw [rescaledEntrance, ←DiskPatch.thickMap_scaleBase (inv_pos.mpr d)]
 exact (DiskPatch.injectiveRegularOn_thickMap ..).compWith (C.regular_planarChart.prodMap (InjectiveRegularOn.id ({0}:Set ℂ))) <|
    by intro x i; rw[DiskPatch.thickMap_scaleBase];exact ⟨C.closedPlane_subset (C.scaled_mem d i).1,i.2⟩

lemma scaled_entrance (d : 0 < s)
   {x} (h : x ∈ Surgery.zeroSection (closedAnnulus s)) (k : C.rescaledEntrance s x ∈
       C.zeroSection) :
     scaleBase s⁻¹ x ∈ rootCircle := by
 have i :=
   mem_closedUnitDisk.mp ((C.planarChart_F (C.closedPlane_subset (C.scaled_mem d h).1)).mp k.1)
 rw [scaleBase_eq] at i
 exact rootCircle_iff.mpr ⟨i.antisymm
    (by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr d).le,
             le_inv_mul_iff₀ d, mul_one];exact h.1.1), h.2⟩

lemma torusImage_closedExterior (d : 0 < s) (e : s ≤ 1) :
   C.thickRegion (complexDisk s⁻¹) = C.zeroSection∪C.rootAnnulus s := by
 apply Subset.antisymm
 · rintro ⟨z,y⟩ ⟨(⟨v,⟨m,j⟩,rfl⟩|u),rfl⟩
   · rcases le_total ‖v‖ 1 with q|q
     · exact Or.inl ⟨C.maps_planarRegion ⟨mem_closedUnitDisk.mpr q, j⟩, rfl⟩
     right
     exact ⟨scaleBase s (v, 0), ⟨⟨(by
       rw[scaleBase_eq, norm_smul, Real.norm_of_nonneg d.le];simpa using mul_le_mul_of_nonneg_left q d.le),
       (by rw [scaleBase_eq,norm_smul,Real.norm_of_nonneg d.le];
           simpa [d.ne'] using mul_le_mul_of_nonneg_left (complexDisk_mem.mp m) d.le)⟩, rfl⟩,
       by rw[rescaledEntrance,comp_apply,scaleBase_linv d.ne'];rfl⟩
   exact Or.inl ⟨Or.inr u, rfl⟩

 apply union_subset
 · unfold thickRegion PuncturedDisk.zeroSection regionOver surfaceRegion planarRegion
   exact prod_mono (union_subset_union (image_mono
      (inter_subset_inter_left _ (closedBall_subset_closedBall ((one_le_inv₀ d).mpr e)))) .rfl) .rfl
 rintro _ ⟨x, i, rfl⟩
 exact ⟨Or.inl ⟨_, ⟨complexDisk_mem.mpr (C.scaled_mem d i).2, (C.scaled_mem d i).1⟩, rfl⟩, i.2⟩

end PuncturedDisk

namespace FramedSurface
variable {t : FramedSurface} {f : ChartMap} {s : ℝ}

lemma localReplacement_ext
   (d : 0 < s)(e : s ≤ 1)
   (c : InjectiveRegularOn f (zeroSection (closedAnnulus s)))(u : Untwisted f)
   (q : AgreesNearCircle t.root.chart (f ∘ scaleBase s))
   (k : Disjoint t.offRoot (collarAnnulus f s)) :
   ∃w, t.LocalReplacement (DiskPatch.centered (inv_pos.mpr d)) f (t.support ∪ collarAnnulus f s)
     w := by
 obtain ⟨r, p⟩ :=
   IntertwinesNear.start (t.base.rescaledEntrance_injectiveRegularOn d)
     (isCompact_zeroSection (isCompact_closedAnnulus _)) f

 obtain ⟨w, m, a⟩ :=
   glue_germs t.base.isCompact_zeroSection ((isCompact_zeroSection
         (isCompact_closedAnnulus _)).image_of_continuousOn
      (t.base.rescaledEntrance_injectiveRegularOn d).cont)
    (show ∀x ∈ t.base.zeroSection ∩ t.base.rootAnnulus s, t.chart=ᶠ[𝓝 x] r by
      rintro _ ⟨i, y, v, rfl⟩
      apply RegularAt.eventuallyEq_of_comp ((t.base.rescaledEntrance_injectiveRegularOn d).regularAt
          _ v)
      have b := q.eventuallyEq_at (t.base.scaled_entrance d v i)
      have n : t.root.chart ∘ scaleBase s⁻¹ =ᶠ[𝓝 y] f :=
        (b.comp_tendsto (scaleBase s⁻¹).continuous.continuousAt).trans
          (Eventually.of_forall <| fun x=>congrArg f (scaleBase_rinv d.ne' x))
      exact n.trans (p y v).symm)
 have j := p.shift (t.base.rescaledEntrance_injectiveRegularOn d) a

 have z :
    InjectiveRegularOn w (t.base.rootAnnulus s ∪ ⋃i ∈ (univ : Set Unit), t.base.zeroSection) := by

    refine injectiveRegularOn_clusters (M := fun _ => t.offRoot) (j.injectiveRegularOn
        (t.base.rescaledEntrance_injectiveRegularOn d) c)
      (fun _ _=> t.regular.congr (fun _ i=>m.filter_mono <| nhds_le_nhdsSet i))
      (fun _ _ => ?_)
      (fun i _ y _ d => (d (Subsingleton.elim ..)).elim)
      (fun _ _ => by rw[PuncturedDisk.rootAnnulus, j.image];exact k.symm)
    rintro x ⟨i, n⟩
    rw[(m.filter_mono (nhds_le_nhdsSet i)).eq_of_nhds]
    refine ⟨t.support_eq ▸ mem_image_of_mem _ i, ?_⟩
    rintro ⟨y, p, h⟩
    have b := t.regular.inj (t.base.entrance_on p) i h
    apply n
    exact ⟨scaleBase s y, scaled_circle_in_annulus d e p, by rw [PuncturedDisk.rescaledEntrance, comp_apply, scaleBase_linv d.ne'];exact b⟩

 refine ⟨w, ?_, ?_, u, ?_, ?_, ?_⟩
 · intro p h x n
   rw [DiskPatch.openDisk, DiskPatch.mem_image]
   have L := t.base.norm_lt_one h n
   simp [DiskPatch.centered, DiskPatch.inverse, DiskPatch.chart, abs_of_pos d]
   exact (mul_lt_mul_of_pos_left L d).trans_le (by simpa using e)
 · rw [DiskPatch.complexDisk_closedDisk, t.base.torusImage_closedExterior d e, union_comm]
   simpa [iUnion_const] using z
 · rw[DiskPatch.thickMap_scaleBase]; apply eventually_nhdsSet_iff_forall.mpr
   intro x h
   exact j _ (zeroSection_mono (unitCircleSet_closedAnnulus e) (zeroSection_unitCircleSet.symm ▸ h))
 · exact fun x y => m.filter_mono (nhds_le_nhdsSet
     (show (x, 0) ∈ t.base.zeroSection from ⟨(t.base.axes_in y).1, rfl⟩))
 rw [DiskPatch.complexDisk_closedDisk, t.base.torusImage_closedExterior d e, image_union,
     PuncturedDisk.rootAnnulus,
    EqOn.image_eq (show EqOn w t.chart t.base.zeroSection from
       fun _ i=>(m.filter_mono <| nhds_le_nhdsSet i).eq_of_nhds),
    j.image, ←t.support_eq]
 rfl

end FramedSurface

namespace Grope

lemma Embedded.extend_root
    {s : ℝ}{x : Grope}{f : ChartMap}
    (d : 0 < s)(e : s ≤ 1)
    (c : InjectiveRegularOn f (zeroSection (closedAnnulus s)))(u : Untwisted f)
    (a : x.Embedded) (b:¬x.IsLeaf)
    (q : AgreesNearCircle x.root.chart (f ∘ scaleBase s))
    (k : Disjoint x.offRoot (collarAnnulus f s)) :
    ∃y : Grope, y.Embedded ∧ y.TrimsRoot x f s ∧ x.PreservesStages y := by
 cases x with
 | leaf =>exact (b (by simp[IsLeaf])).elim
 | attach r h=>
   obtain ⟨w, p⟩ := FramedSurface.localReplacement_ext (t := r.surface) d e c u q
     (k.mono_left (sdiff_subset_sdiff_left
       (show r.surface.support ⊆ (Grope.attach r h).support from r.surface_subset.trans (stage_subset h))))
   obtain ⟨y, v, l, g, z⟩ := repattern r h a p
     (disjoint_union_left.mpr ⟨dis_attachedSupport r h a, (k.mono_left (attachedSupport_offRoot r h a)).symm⟩)
   exact ⟨y, v, ⟨d, e, c, l, q,
     by rw[g,←replace_support r h a,replacedSupport_eq,replacedSupport_eq,union_right_comm],k⟩,z⟩

namespace TrimsRoot
variable {s : ℝ} {x y : Grope} {f : ChartMap}

lemma base (a : TrimsRoot x y f s) : x.root.image ⊆ collarAnnulus f s := by
 rw[FramedLoop.image, a.initial.image_eq];exact image_mono (zeroSection_unitCircleSet ▸ zeroSection_mono (unitCircleSet_closedAnnulus a.le_one))

lemma root_subset_collar (a : TrimsRoot x y f s) : y.root.image ⊆ collarAnnulus f s := by
 rw[FramedLoop.image, a.final_eq.image_eq, image_comp]
 exact image_mono (image_subset_iff.mpr (scaled_circle_in_annulus a.pos a.le_one))

lemma support_subset (a : TrimsRoot x y f s) : y.support ⊆ x.support :=
  a.support_eq.symm ▸ subset_union_left

lemma disjoint_roots (a : TrimsRoot x y f s) (h : s < 1) :
    Disjoint y.root.image x.root.image := by
 apply disjoint_left.mpr
 rintro _ ⟨u, m, rfl⟩ ⟨v, k, b⟩
 have p := a.regular.inj (scaled_circle_in_annulus a.pos a.le_one m)
     (zeroSection_mono (unitCircleSet_closedAnnulus a.le_one) (zeroSection_unitCircleSet.symm ▸ k)
      ) (((a.final_eq.eqOn m).symm.trans b.symm).trans (a.initial.eqOn k))
 have c := rootCircle_iff.mp k
 rw[←p, scaleBase_eq, norm_smul, (rootCircle_iff.mp m).1, mul_one,
     Real.norm_of_nonneg a.pos.le] at c
 exact h.ne c.1

lemma subset_offRoot (a : TrimsRoot x y f s) (h : s < 1) :
    y.support ⊆ x.offRoot := by
 refine subset_sdiff.mpr ⟨a.support_subset, ?_⟩
 rw[y.support_eq_union, disjoint_union_left]
 exact ⟨a.disjoint.mono_right a.base, a.disjoint_roots h⟩

lemma offRoot_chart (a : TrimsRoot x y f s) :
   x.offRoot = y.offRoot∪ f '' (zeroSection (closedAnnulus s) \ rootCircle) := by
 have i : rootCircle ⊆ zeroSection (closedAnnulus s) :=
   zeroSection_unitCircleSet ▸ zeroSection_mono (unitCircleSet_closedAnnulus a.le_one)
 have d := a.support_eq.trans (show _ = y.offRoot∪ collarAnnulus f s by
     nth_rw 1 [y.support_eq_union]
     rw[union_assoc, union_eq_self_of_subset_left a.root_subset_collar])
 rw[a.regular.inj.image_sdiff_subset i, ←a.initial.image_eq]
 change _ = y.offRoot∪(collarAnnulus f s\x.root.image)
 rw[offRoot, d, union_sdiff_distrib, sdiff_eq_left.mpr (a.disjoint.mono_right a.base)]

end TrimsRoot

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {V U R : Set ComplexPlanePair}
namespace Grope
variable {x : Grope} {l k : List StageKind}

lemma hasStages_neIsLeaf (h : x.HasStages l) (v : l≠[]):¬x.IsLeaf := by
   intro w
   have i := eq_leaf w
   have j := congr_arg (fun x => x.HasStages l) i
   exact v (hasStages_leaf.mp (Eq.mp j h))

lemma Embedded.exists_diskCap (h : x.Embedded)
   (g : x.HasStages l)(m : StageKind.capped ∈ l)
   (e : x.offRoot ⊆ U)(o : IsOpen U) :
   ∃d, AgreesNearCircle d x.root.chart ∧ DiskCap d U := by
 obtain ⟨r, ⟨y, j, t, a⟩, v⟩ :=
    ((h.trimsRoot (hasStages_neIsLeaf g (by intro u; simp [u] at m))
      AgreesNearCircle.rfl).and self_mem_nhdsWithin).exists
 have w : BoundsIn U (x.root.chart ∘ scaledCircle r) :=
    congr_arg (BoundsIn U) t.final_eq.rootParam_eq ▸ j.bounded m (a _ g) ((t.subset_offRoot v).trans e)
 have p : ∀z ∈ closedAnnulus r,‖z‖ < 1→coreDisk x.root.chart z ∈ U := by
    intro z i b; apply e
    rw[t.offRoot_chart]
    exact Or.inr ⟨(z, 0), ⟨⟨i, rfl⟩, fun l => b.ne (rootCircle_iff.mp l).1⟩, rfl⟩
 obtain ⟨d, u, f⟩ := diskCap_fill o t.pos t.le_one t.regular x.root.untwisted p w
 exact ⟨_, f.symm.filter_mono (nhdsSet_mono (zeroSection_unitCircleSet ▸ zeroSection_mono
         (unitCircleSet_closedAnnulus t.le_one))), u⟩

lemma Embedded.killsNearbyLoops_truncate
   (t : x.Embedded)(g : x.HasStages (l++k))
   (e : StageKind.capped ∈ k)
   (o : IsOpen V)(v : x.support ⊆ V) :
   ∃y : Grope, y.Embedded ∧ AgreesNearCircle y.root.chart x.root.chart ∧ y.HasStages l ∧
      y.support ⊆ x.support ∧ y.offRoot ⊆ x.offRoot ∧ KillsNearbyLoops V y.support := by
 obtain ⟨y, a, d, r, u, rfl⟩ := split_hasStages g
 have p := r.compatibleGrafts t
 exact ⟨_, p.embedded, r.root_agrees.sym, d, r.support_subset,
      sdiff_subset_sdiff r.support_subset (le_of_eq r.root_agrees.Z_eq),
      p.embedded.killsNearbyLoops o (r.support_subset.trans v) <| fun i=>(r i).circle_eq ▸
        (p.embedded_grafts i).bounded e (u i) ((r.branch_subset _).trans v)⟩

end Grope

namespace CollaredGrope
variable {x : CollaredGrope V} {l k : List StageKind}

def toFamily(x : CollaredGrope V) : GropeFamily Unit V := fun _ => x

@[simp] lemma toFamily_w(x : CollaredGrope V) : x.toFamily.support = x.support := by
  simp [GropeFamily.support, toFamily, iUnion_const]

lemma apart_toFamily(x : CollaredGrope V) : x.toFamily.Disjoint :=
  fun _ _ n => (n (Subsingleton.elim ..)).elim

lemma boundsIn_bound
   (g : x.grope.HasStages l)
   (e : StageKind.capped ∈ l)
   (u : x.support ⊆ U) :
   BoundsIn U x.collar.root.circle := by
 rw[←x.root_agrees.circle_eq]
 exact x.embedded.bounded e g (x.grope_subset.trans u)

lemma killsNearbyLoops_truncate
   (g : x.grope.HasStages (l++k))
   (e : StageKind.capped ∈ k)
   (o : IsOpen V) :
   ∃y : CollaredGrope V, y.collar = x.collar ∧ y.support ⊆ x.support ∧ y.grope.HasStages l ∧
     KillsNearbyLoops V y.grope.support := by
 obtain ⟨z, b, m, h, w, s, u⟩ :=
   x.embedded.killsNearbyLoops_truncate g e o (x.grope_subset.trans x.support_subset)
 exact ⟨⟨_, _, b, m.chain x.root_agrees, s.trans x.offRoot_subset⟩, rfl,
    union_subset_union Subset.rfl w, h, u⟩

lemma exists_capped_extension
   {u : Grope}{a : u.TipIndex→Grope}
   (g : x.grope = u.graft a)
   (y : u.RootsAgree a)
   (f : ∀i, (a i).HasStages k)
   (e : StageKind.capped ∈ k)
   (v : x.grope.support ⊆ U)(o : IsOpen V)(w : IsOpen U)
   (j : U ⊆ V) :
   ∃z : CollaredGrope V, z.collar = x.collar ∧ z.grope = u ∧ z.support ⊆ x.support ∧
     ∃d, z.toFamily.GenericCaps d ∧ diskUnion d univ ⊆ U := by
 have t:= y.compatibleGrafts <|show (u.graft a).Embedded from g ▸ x.embedded
 let z : CollaredGrope V := ⟨x.collar, u, t.embedded, y.root_agrees.sym.chain (g ▸ x.root_agrees),
    y.offRoot_subset.trans (show (u.graft a).offRoot ⊆ _ from g ▸ x.offRoot_subset)⟩
 refine ⟨z, rfl, rfl, ?_, ?_⟩
 · exact union_subset_union Subset.rfl (g ▸ y.support_subset)
 set N := U \ z.toFamily.support
 have no : IsOpen N := isOpen_diff_of_subset (z.toFamily.isOpen_diff o) w j
 have aa(i : u.TipIndex) : (a i).offRoot ⊆ N := by
   rw [show N = U\z.support from congr_arg (U \ ·) z.toFamily_w]
   exact subset_sdiff.mpr ⟨(((t.offRoot_subset _).trans ((u.graft a).offRoot_subset)).trans
         (g ▸ v)),
       disjoint_union_right.mpr
        ⟨disjoint_left.mpr fun _ m => (x.offRoot_subset ((g.symm ▸ t.offRoot_subset i) m)).2, t.disjoint_base _⟩⟩
 obtain ⟨d, m, n⟩ := z.apart_toFamily.exists_caps
    (sdiff_subset_sdiff_left j : N⊆V\z.toFamily.support) no <| by
       intro i
       obtain ⟨_, g, u⟩ := (t.embedded_grafts _).exists_diskCap (f i.2) e (aa _) no
       exact ⟨_, g.chain (y _), u⟩
 refine ⟨d, m, ?_⟩
 rintro _ ⟨p, u1, rfl⟩
 rcases (mem_closedUnitDisk.mp u1.2).lt_or_eq with h|h
 · exact (n _ u1 h).1
 exact ((y.support_subset).trans (show (u.graft a).support⊆U from g ▸ v)) <| u.boundaryAt_in _ <| m.boundary_mem h

abbrev CapFamily(t : CollaredGrope V) : Type := t.toFamily.TipIndex→ChartMap

structure CappedPresentation (t : CollaredGrope V) (d : t.CapFamily) : Prop where
   caps : t.toFamily.GenericCaps d
   head_plain : ∃l, t.grope.HasStages (.plain::l)
   killsNearbyLoops : KillsNearbyLoops V (t.grope.support∪diskUnion d univ)

lemma exists_cappedPresentation
   (g : x.grope.HasStages ((.plain::l)++[.capped]))
   (w : KillsNearbyLoops V x.grope.support)
   (o : IsOpen V) (u : IsOpen U)
   (v : x.support ⊆ U) :
   ∃t : CollaredGrope V, t.collar = x.collar ∧ t.grope.HasStages (.plain::l) ∧
      ∃d : t.CapFamily, t.CappedPresentation d ∧ t.toFamily.cappedSupport d ⊆ U := by
 obtain ⟨M, j, e, a, s, n⟩ := w.exists_openNeighborhood u (x.grope_subset.trans v)
 obtain ⟨b, c, b1, h, r, q⟩ := Grope.split_hasStages g
 obtain ⟨z, z1, z2, y, d, p, m⟩ :=
   exists_capped_extension q h r (show StageKind.capped∈[.capped] by simp)
   a o e s
 have f : z.grope.HasStages (.plain::l) := z2 ▸ b1
 refine ⟨_, z1, f, _, ⟨p, ⟨_, f⟩, ?_⟩, ?_⟩
 · have p:z.grope.support⊆x.grope.support:=by rw[q,z2];exact h.support_subset
   exact ⟨_, e, union_subset (p.trans a) m, s, n⟩
 refine union_subset ?_ (m.trans j)
 rw[toFamily_w]; exact y.trans v

end CollaredGrope

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {V W U : Set ComplexPlanePair}
variable {a b : ExteriorCollar V} {x t y : CollaredGrope V}

def possibleCapUnions (t : CollaredGrope V) (W : Set ComplexPlanePair) :
    Set (Set ComplexPlanePair) :=
  {Y|∃d:t.CapFamily,t.CappedPresentation d ∧ t.toFamily.cappedSupport d =Y ∧ Disjoint W Y}

lemma possibleCapUnions.fillingRegions
    (o : IsOpen V)(i : W ⊆ V)(u : IsOpen (V\W)) :
     FillingRegions V W (possibleCapUnions t W) :=
  ⟨o,i,u,by rintro _ ⟨_,s,rfl,-⟩; exact s.caps.isOpen_diff o,
   by rintro _ ⟨_,-,-,w⟩;exact w⟩

structure FillableCollars {V : Set ComplexPlanePair} (a b : ExteriorCollar V) : Prop where
  isOpen : IsOpen V
  killsCompactLoops : BoundsIn V a.root.circle → KillsCompactLoops V a.collar
  available : ∀{t : CollaredGrope V}, t.collar = b→∀{d : t.CapFamily}, t.CappedPresentation d →
    Disjoint a.collar (t.toFamily.cappedSupport d) →
    BoundsIn (V\t.toFamily.cappedSupport d) a.root.circle →
       PreservesFillings (V\t.toFamily.cappedSupport d) V
  fillable : ∀{t : CollaredGrope V}, t.collar = b→∀{d : t.CapFamily}, t.CappedPresentation d →
     ∀{W : Set ComplexPlanePair}, a.collar ⊆ W→ IsOpen (V\W)→
        (∃K ⊆ V, IsCompact K ∧ W ⊆ a.collar∪K) → Disjoint W (t.toFamily.cappedSupport d) →
        (a.openCollar ⊆ regularSheetLocus W) → AgreeNear a.openCollar a.openCollar W →
      FinitelyFillable V W (possibleCapUnions t W) a.openCollar

variable {d : t.CapFamily} {l k : List StageKind}

lemma ExteriorCollar.trivialGropeW (a : ExteriorCollar V) :
    a.trivialGrope.toFamily.support = a.collar := by
 rw [CollaredGrope.toFamily_w, a.trivialGrope.support_eq, ExteriorCollar.trivialGrope]
 simp

namespace FillableCollars

lemma extends_fillings
    (b1 : FillableCollars a b)
    (u : t.collar = b)(s : t.CappedPresentation d)
    (v : Disjoint a.collar (t.toFamily.cappedSupport d))
    (h : BoundsIn (V\t.toFamily.cappedSupport d) a.root.circle) :
   a.trivialGrope.toFamily.ExteriorCondition (t.toFamily.cappedSupport d) := by
 have r := s.caps.isOpen_diff b1.isOpen
 refine ⟨CollaredGrope.apart_toFamily _, r, a.trivialGropeW.symm ▸ v,
   a.trivialGropeW.symm ▸ b1.killsCompactLoops (h.mono sdiff_subset),
   PreservesFillings.trans ((a.trivialGrope.apart_toFamily).preservesFillings_of_leaves r
    (isOpen_diff_of_subset (a.trivialGrope.toFamily.isOpen_diff b1.isOpen) r sdiff_subset)
    (subset_sdiff.mpr ⟨a.trivialGrope.toFamily.support_subset, a.trivialGropeW.symm ▸ v⟩) ?_)
    (b1.available u s v h)⟩
 intro _
 simp [ExteriorCollar.trivialGrope, CollaredGrope.toFamily]

lemma propagates_regularLocus
   {c : x.CapFamily}
   (b1 : FillableCollars a b)
   (p : x.collar = a)(u : t.collar = b)
   (v : x.toFamily.GenericCaps c)(s : t.CappedPresentation d)
   (y : Disjoint (x.toFamily.cappedSupport c) (t.toFamily.cappedSupport d)) :
    FinitelyFillable V (x.toFamily.cappedSupport c) (possibleCapUnions t
        (x.toFamily.cappedSupport c)) (regularSheetLocus (x.toFamily.cappedSupport c)) := by
 subst a
 have j : x.collar.collar ⊆ x.toFamily.cappedSupport c :=
   (x.toFamily_w.symm ▸ x.collar_subset : x.collar.collar ⊆ x.toFamily.support).trans
    subset_union_left
 have g := b1.fillable u s j (v.isOpen_diff b1.isOpen)
   (by
     refine ⟨_, union_subset (x.grope_subset.trans x.support_subset) v.sub,
         x.grope.isCompact_support.union v.isCompact_caps, ?_⟩
     rw[GropeFamily.cappedSupport, CollaredGrope.toFamily_w, CollaredGrope.support, union_assoc])
     y (v.propagation.collars_regular ()) (v.propagation.area ())
 apply v.propagation.fillable_of_collars (possibleCapUnions.fillingRegions b1.isOpen
     v.support_subset (v.isOpen_diff b1.isOpen))
 simpa [CollaredGrope.toFamily, iUnion_const] using g

lemma boundsIn
   {c : x.CapFamily}(b1 : FillableCollars a b)
   (p : x.collar = a)(u : t.collar = b)
   (v : x.toFamily.GenericCaps c) :
    ∀Y ∈ possibleCapUnions t (x.toFamily.cappedSupport c), PreservesFillings (V\Y) V := by
   rintro _ ⟨s, w, rfl, m⟩
   subst a
   exact b1.available u w (m.mono_left
      ((x.collar_subset.trans (x.toFamily.grope_subset ())).trans subset_union_left))
      ((v.root_bounds ()).mono <| subset_sdiff.mpr ⟨v.support_subset,m⟩)

lemma extends_fillings_off
   (b1 : FillableCollars a b)
   (p : x.collar = a)(u : t.collar = b)
   (s : t.CappedPresentation d)
   (g : x.toFamily.ExteriorCondition (t.toFamily.cappedSupport d))
   (m : x.grope.HasStages k)
   (l : List StageKind) :
   ∃x : CollaredGrope V, x.collar = a ∧ x.grope.HasStages (k++l) ∧
      ∃d : t.CapFamily, t.CappedPresentation d ∧ x.toFamily.ExteriorCondition
        (t.toFamily.cappedSupport d) := by
 induction l generalizing k d x with
 | nil => exact ⟨x,p,by simpa,_,s,g⟩
 | cons j l ih=>
   obtain ⟨c, v, y⟩ := g.start b1.isOpen
   obtain ⟨_, ⟨h, e, rfl, _⟩, z, c', n, q⟩ :=
     v.exists_one_stage_extensions g.killsCompactLoops (possibleCapUnions.fillingRegions b1.isOpen
         v.support_subset (v.isOpen_diff b1.isOpen))
      (b1.propagates_regularLocus p u v s y) (b1.boundsIn p u v) j
   let r := c'.grow ()
   have h : r.toFamily = c'.grow := rfl
   simpa [List.append_assoc] using
     ih (x := r) p e (h.symm ▸ q) (c'.hasStages_append () m n)

lemma exists_grope
    (b1 : FillableCollars a b)
    (u : t.collar = b)(s : t.CappedPresentation d)
    (v : Disjoint a.collar (t.toFamily.cappedSupport d))
    (h : BoundsIn (V\t.toFamily.cappedSupport d) a.root.circle)
    (l : List StageKind) :
   ∃x : CollaredGrope V, x.collar = a ∧ x.grope.HasStages l ∧ KillsCompactLoops V x.support ∧
       ∃d : t.CapFamily, t.CappedPresentation d ∧ Disjoint x.support
         (t.toFamily.cappedSupport d) := by
  obtain ⟨x, e, m, _, s, y⟩ :=
    b1.extends_fillings_off rfl u s (b1.extends_fillings u s v h) (k := [])
      (by simp [ExteriorCollar.trivialGrope]) l
  exact ⟨_, e, m, x.toFamily_w ▸ y.killsCompactLoops, _, s, x.toFamily_w ▸ y.avoids⟩

variable {z : CollaredGrope V}

lemma exists_compatible_pair {ps : List StageKind}
    (b1 : FillableCollars a b)(a1 : FillableCollars b a)
    (p : x.collar = a)(q : y.collar = b)
    (tx : x.grope.HasStages ((.plain::ps++[.capped])++[.capped]))
    (ty : y.grope.HasStages ((.plain::ps++[.capped])++[.capped]))
    (d : Disjoint x.support y.support)
    (l : List StageKind) :
    ∃u v : CollaredGrope V, u.collar = a ∧ v.collar = b ∧
       u.grope.HasStages (.plain::l) ∧ v.grope.HasStages (.plain::l) ∧
       Disjoint u.support v.support ∧
       KillsNearbyLoops V u.grope.support ∧ KillsNearbyLoops V v.grope.support := by
  obtain ⟨z, r, u, g, w⟩ := CollaredGrope.killsNearbyLoops_truncate ty
    (l := (.plain::ps++[.capped])) (k := [.capped]) (by simp) b1.isOpen

  obtain ⟨t, e, _, f, n, j⟩ := CollaredGrope.exists_cappedPresentation g w b1.isOpen x.isOpen_diff
     (l := ps) (subset_sdiff.mpr ⟨z.support_subset, d.symm.mono_left u⟩)
  have dx : Disjoint x.support (t.toFamily.cappedSupport f) := disjoint_right.mpr fun _ a => (j a).2
  obtain ⟨c, m, t1, t2, y', n', fl⟩ := b1.exists_grope (e.trans (r.trans q)) n
    (p ▸ dx.mono_left x.collar_subset)
    (p ▸ CollaredGrope.boundsIn_bound tx (by simp) (subset_sdiff.mpr ⟨x.support_subset, dx⟩))
    ((.plain::l)++[.capped])

  obtain ⟨u, a, k, d', s', h'⟩ :=
    CollaredGrope.exists_cappedPresentation t1 (t2 _ c.grope_subset c.grope.isCompact_support)
      a1.isOpen
    (n'.caps.isOpen_diff a1.isOpen) (subset_sdiff.mpr ⟨c.support_subset, fl⟩)
  have et : t.collar = b := e.trans (r.trans q)
  have yu : Disjoint (t.toFamily.cappedSupport y') (u.toFamily.cappedSupport d') :=
    disjoint_right.mpr fun _ i => (h' i).2
  obtain ⟨v, v1, v2, v3, _, s, w⟩ := a1.exists_grope (a.trans m) s'
    (et ▸ yu.mono_left ((t.collar_subset.trans (t.toFamily.grope_subset ())).trans subset_union_left))
    (et ▸ (n'.caps.root_bounds ()).mono (subset_sdiff.mpr ⟨n'.caps.support_subset, yu⟩))
     (.plain::l)

  exact ⟨u, v, a.trans m, v1, k, v2,
     w.symm.mono_left ((u.toFamily.grope_subset ()).trans subset_union_left),
     s.killsNearbyLoops.mono_source subset_union_left, v3 _ v.grope_subset v.grope.isCompact_support⟩

end FillableCollars

end

end OAI.Geometry.DifferentialTopology.Surgery
