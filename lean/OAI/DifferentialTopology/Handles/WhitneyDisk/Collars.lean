module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.LensCoordinates

namespace OAI

@[expose] public section

/-! Collars approaching the boundary of the bigon. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

def truncatedBigon (r : ℝ) : Set complexTwoSpace :=
    inFirstPlane (closedBigon \ {x|x ∈ openBigon ∧ ‖bigonToPlane x‖<r})
variable {r : ℝ}

lemma truncatedBigon_subset : truncatedBigon r ⊆ inFirstPlane closedBigon :=
    prod_mono sdiff_subset Subset.rfl
lemma bigonBoundary_truncatedBigon : inFirstPlane bigonBoundary ⊆ truncatedBigon r :=
    prod_mono (sdiff_subset_sdiff Subset.rfl (fun _ x => x.1)) Subset.rfl
lemma isOpen_innerBigon (r : ℝ) : IsOpen {x|x ∈ openBigon ∧ ‖bigonToPlane x‖<r} := by
 exact isOpen_iff_mem_nhds.mpr (fun _ h => inter_mem
  (isOpen_openBigon.mem_nhds h.1) (((smoothAt_bigonToPlane h.1).continuousAt.norm).eventually <| gt_mem_nhds h.2))
lemma isCompact_truncatedBigon (r) : IsCompact (truncatedBigon r) := by
 suffices truncatedBigon r = inFirstPlane closedBigon\Prod.fst ⁻¹' {x|x ∈ openBigon ∧ ‖bigonToPlane x‖<r} by
   rw[this]; exact isCompact_planarBigon.inter_right ((isOpen_innerBigon r).preimage continuous_fst).isClosed_compl
 ext
 simp[mem_inFirstPlane, truncatedBigon]; tauto

lemma truncatedBigon_thin {U} (v : U ∈ 𝓝ˢ (inFirstPlane bigonBoundary)) :
    ∀ᶠr:ℝ in atTop,truncatedBigon r⊆U:= by
 obtain ⟨V, o, e, b⟩ := mem_nhdsSet_iff_exists.mp v
 have j :∀ z ∈ (inFirstPlane closedBigon ∩ Vᶜ), z.1 ∈ openBigon := by
   rintro _ ⟨⟨u, w⟩, p⟩
   exact by_contra fun q => p <|e ⟨⟨u, q⟩, w⟩
 obtain ⟨a, h⟩ := (isCompact_planarBigon.inter_right o.isClosed_compl).exists_bound_of_continuousOn
   (f := bigonToPlane ∘ Prod.fst) (fun _ l => ((smoothAt_bigonToPlane (j _ l)).continuousAt.comp continuousAt_fst).continuousWithinAt)
 exact (eventually_gt_atTop a).mono fun _ w => fun z x => b <|by_contra fun q =>
   let v := And.intro (truncatedBigon_subset x) (show z ∈ Vᶜ from q)
   x.1.2 ⟨j _ v, (h _ v).trans_lt w⟩

def scaledDiskChart (r : ℝ) : ambientSelfMap := Prod.map planeToBigon id ∘ radialScaling r
def inverseDiskChart (r : ℝ) : ambientSelfMap := radialScaling r⁻¹ ∘ Prod.map bigonToPlane id
variable {x : complexTwoSpace}

@[simp] lemma scaledDiskChart_snd : (scaledDiskChart r x).2 = x.2 := rfl
lemma scaledDiskChart_fst_mem (x) : (scaledDiskChart r x).1 ∈ openBigon := planeToBigon_in _
@[simp] lemma bigonToPlane_scaledDiskChart (x) : bigonToPlane (scaledDiskChart r x).1 = r • x.1 := bigonToPlane_planeToBigon _
lemma inverseDiskChart_scaledDiskChart (p : 0<r) (x) : inverseDiskChart r
    (scaledDiskChart r x) = x := by

 refine Prod.ext ?_ rfl
 change r⁻¹ • bigonToPlane (scaledDiskChart r x).1 = _
 rw[bigonToPlane_scaledDiskChart, inv_smul_smul₀ p.ne']
lemma scaledDiskChart_inverseDiskChart (p : 0<r) (h : x.1 ∈ openBigon) : scaledDiskChart r
    (inverseDiskChart r x) = x := by
 refine Prod.ext ?_ rfl
 change planeToBigon (r • r⁻¹ • bigonToPlane x.1) = _
 rw [smul_inv_smul₀ p.ne', planeToBigon_bigonToPlane h]

lemma diffeoOn_scaledDiskChart (p : 0<r) (K) : DiffeoOn (scaledDiskChart r) K :=
 DiffeoOn.join (f := radialScaling r) ⟨fun _ _ => radialScaling_localDiffeoAt p.ne' _, (radialScaling_iso p.ne').injective.injOn⟩
   ((diffeoOn_planeToBigon univ).prodMap (DiffeoOn.id univ)) (fun _ _ => ⟨trivial, trivial⟩)
lemma inverseGerms_scaledDiskChart (p : 0<r) (x) : InverseGerms (scaledDiskChart r)
    (inverseDiskChart r) x := by
 exact ⟨⟨(diffeoOn_scaledDiskChart p univ).smoothAt _ trivial, by
     have := scaledDiskChart_fst_mem (r := r) x
     exact (show SmoothAt (Prod.map bigonToPlane id) _ by change SmoothAt (fun x : complexTwoSpace => (bigonToPlane x.1, x.2)) _; fun_prop (disch := assumption)).thenComp (SmoothAt.lin _ _),
   Eventually.of_forall <| inverseDiskChart_scaledDiskChart p⟩,
   Eventually.mono ((isOpen_openBigon.preimage continuous_fst).eventually_mem
     (x := scaledDiskChart r x) (scaledDiskChart_fst_mem _)) (fun _ => scaledDiskChart_inverseDiskChart p)⟩
lemma scaledDiskChart_truncatedBigon (p : 0<r) :
    scaledDiskChart r x ∈ truncatedBigon r ↔ 1 ≤‖x.1‖ ∧ x.2 = 0 := by
   simp [truncatedBigon, mem_inFirstPlane, openBigon_closedBigon (scaledDiskChart_fst_mem _), scaledDiskChart_fst_mem,
      abs_of_pos p, le_mul_iff_one_le_right p]

lemma mem_boundary_iff {x : complexTwoSpace} (w : x ∈ truncatedBigon r) :
    x ∈ inFirstPlane bigonBoundary ↔ x.1 ∉ openBigon := ⟨fun y => y.1.2, fun h => ⟨⟨w.1.1, h⟩, w.2⟩⟩
lemma scaledDiskChart_side (p : 0<r) : MapsTo (scaledDiskChart r) attachingCircle (truncatedBigon r) := fun _ x =>
    (scaledDiskChart_truncatedBigon p).mpr ⟨(attachingCircle_iff.mp x).1.ge, (attachingCircle_iff.mp x).2⟩

lemma scaledDiskChart_closedBigon (p : 0<r) :
    truncatedBigon r ∪ scaledDiskChart r '' zeroSlice closedUnitDisk = inFirstPlane closedBigon := by
 apply Subset.antisymm
 · exact union_subset truncatedBigon_subset (image_subset_iff.mpr fun _ x =>
     ⟨openBigon_closedBigon (scaledDiskChart_fst_mem _), x.2⟩)
 intro x h
 by_cases b : x ∈ truncatedBigon r
 · exact .inl b
 have w : x.1 ∈ openBigon := by_contra fun e => b (bigonBoundary_truncatedBigon <| ⟨⟨h.1, e⟩, h.2⟩)
 have j := scaledDiskChart_inverseDiskChart p w
 rw [←j, scaledDiskChart_truncatedBigon p] at b
 have v : (inverseDiskChart r x).2 = 0 := h.2
 exact .inr ⟨_, ⟨mem_closedUnitDisk_iff.mpr (le_of_not_ge fun e => b ⟨e, v⟩), v⟩, j⟩

def openCollar (r : ℝ) := truncatedBigon r\inFirstPlane bigonBoundary

lemma openCollar_eq (p : 0<r) :
     openCollar r = scaledDiskChart r '' inFirstPlane {x|1 ≤‖x‖} := by

  apply Subset.antisymm
  · intro x h
    have w := scaledDiskChart_inverseDiskChart p (by_contra fun q => h.2 ((mem_boundary_iff h.1).mpr q))
    exact ⟨_, (scaledDiskChart_truncatedBigon p).mp (w.symm ▸ h.1), w⟩
  rintro _ ⟨z, h, rfl⟩
  exact ⟨(scaledDiskChart_truncatedBigon p).mpr h,
    fun y => y.1.2 (scaledDiskChart_fst_mem z)⟩
def diskExterior : Set complexTwoSpace := inFirstPlane {x|1<‖x‖}
lemma near_openCollar (p : 0<r) : openCollar r = (scaledDiskChart r '' attachingCircle) ∪
    (scaledDiskChart r '' diskExterior) := by
 rw [openCollar_eq p, ←image_union]
 congr 1
 ext x; simp [mem_inFirstPlane, attachingCircle_iff, diskExterior]; grind
lemma isPreconnected_diskExterior : IsPreconnected diskExterior := by
  let f (t : ℝ×unitCircle) : ℂ := t.1 • t.2.val
  have : {x : ℂ|1<‖x‖} = f '' (Ioi (1 : ℝ) ×ˢ univ) := by
     apply Subset.antisymm
     · exact fun x w => ⟨(‖x‖, radialDirection x), ⟨w, trivial⟩, scale_radialDirection x⟩
     rintro _ ⟨⟨a, z⟩, ⟨h,-⟩, rfl⟩
     have w : 1<a := h
     simpa [f, norm_smul, abs_of_pos (zero_lt_one.trans w)] using w
  rw[diskExterior, inFirstPlane, this]
  exact IsPreconnected.prod
     ((isPreconnected_Ioi.prod isPreconnected_univ).image _ (by unfold f; fun_prop))
     isPreconnected_singleton

lemma outer_openCollar (p : 0<r) :
    openCollar r \ scaledDiskChart r '' attachingCircle = scaledDiskChart r '' diskExterior := by
 rw[near_openCollar p, union_sdiff_left]
 exact Disjoint.sdiff_eq_left <|disjoint_left.mpr fun x => by
   rintro ⟨u, b, rfl⟩ ⟨v, d, e⟩
   obtain rfl := (diffeoOn_scaledDiskChart p univ).injOn trivial trivial e
   exact (attachingCircle_iff.mp d).1.not_gt b.1

lemma openCollar_side {x} : x ∈ openCollar r ↔ x ∈ truncatedBigon r ∧ x.1 ∈ openBigon :=
    and_congr_right fun w => by rw[mem_boundary_iff w, not_not]
lemma scaledDiskChart_openCollar (p : 0<r) :
    scaledDiskChart r x ∈ openCollar r ↔ 1 ≤‖x.1‖ ∧ x.2 = 0 := by
 rw[openCollar_side, and_iff_left (scaledDiskChart_fst_mem _), scaledDiskChart_truncatedBigon p]

lemma openBigon_avoids_sheets {x} (h : x.1 ∈ openBigon) :
    ¬OnUpperSheet x ∧ ¬OnLowerSheet x := ⟨fun z => ne_of_lt h.2 z.1, fun z => ne_of_lt h.1 z.1.symm⟩
lemma boundary_mem_either_sheet {x} (h : x ∈ inFirstPlane bigonBoundary) :
    OnUpperSheet x ∨ OnLowerSheet x := by
 have v : x.2 = 0 := h.2
 by_cases b : x.1.re^2 = x.1.im
 · exact .inr ⟨b.symm, by simp[v]⟩
 exact .inl ⟨h.1.1.2.eq_or_lt.resolve_right fun w => h.1.2
   ⟨h.1.1.1.lt_of_ne b, w⟩,
   by simp [v]⟩

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
