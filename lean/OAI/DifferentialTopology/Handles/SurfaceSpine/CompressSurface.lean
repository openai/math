module

public import OAI.DifferentialTopology.Handles.SurfaceSpine.RadialArcs

/-! Compression of a surface toward a finite graph of radial arcs and circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

variable (C : HandleSites) (t : FramedSurface) {P : Set unitCircle}
abbrev polarStrip := ℝ × (unitCircle × ℂ)
def polarMap (z : polarStrip) : complexTwoSpace := (ray z.2.1 z.1, z.2.2)
def complementaryDirections (P : Set unitCircle) : Set (unitCircle × ℂ) := Pᶜ ×ˢ {0}
def radialParameters (P : Set unitCircle) := Ioc (0 : ℝ) 1 ×ˢ complementaryDirections P

lemma polarMap_diffeoOn : DiffeoOn polarMap {p|0<p.1} := by
   let g : complexTwoSpace → polarStrip := fun x => (‖x.1‖, radialDirection x.1, x.2)
   have u (z : polarStrip) (v : 0<z.1) : g (polarMap z) = z :=
      Prod.ext (norm_fromPolar (q := (z.2.1, z.1)) v.le) (Prod.ext (radialDirection_fromPolar (q := (z.2.1, z.1)) v) rfl)
   refine ⟨?_, LeftInvOn.injOn (f₁' := g) (fun _ v => u _ v)⟩
   intro z v
   have n : (polarMap z).1 ≠ 0 := fromPolar_ne (q := (z.2.1, z.1)) v
   exact (LeftInverseGerm.immersionAt (g := g)
      ⟨by unfold polarMap ray; fun_prop, by unfold g; fun_prop,
      (continuousAt_fst.eventually (lt_mem_nhds v)).mono u⟩).localDiffeoAt_of_dim_eq
     (by simp [localDim_split, size_unitCircle, localDim_eq_finrank])

def spine (P : Set unitCircle) := radialImages C P ∪ C.axisCircles
lemma spine_subset_surface (P) : spine C P ⊆ C.surface :=
    union_subset (radialImages_subset_surface ..)
    (C.axisCircles_subset_interior.trans sdiff_subset)

lemma isCompact_spine (f : P.Finite) : IsCompact (spine C P) :=
 (isCompact_radialImages C f).union C.isCompact_axisCircles

def thickenedChart := Prod.map C.extendedPlaneChart id ∘ polarMap
def ContainsSiteDirections (P : Set unitCircle) := radialDirection '' C.siteCenters ⊆ P

lemma thickenedChart_avoids_spine (v : ContainsSiteDirections C P) {z} (i : z ∈ radialParameters P) :
 (polarMap z).1 ∉ C.siteCenters ∧ (thickenedChart C z).1 ∈ C.surface \ spine C P ∧
    (thickenedChart C z).2 = 0 := by
 have n : radialDirection (polarMap z).1 ∉ P := by
    rw [show radialDirection (polarMap z).1 = _ from radialDirection_fromPolar (q := (z.2.1, z.1)) i.1.1]; exact i.2.1
 have h : (polarMap z).1 ∉ C.siteCenters := fun m => n (v (mem_image_of_mem _ m))
 have n': (polarMap z).1 ≠ 0 := fromPolar_ne (q := (z.2.1, z.1)) i.1.1
 have d :‖(polarMap z).1‖ ≤ 1 := (norm_fromPolar (q := (z.2.1, z.1)) i.1.1.le).trans_le i.1.2
 refine ⟨h, ⟨(C.mem_filling_iff_norm_le_one h).2.1.mpr d, not_or.mpr ⟨?_, (C.mem_filling_iff_norm_le_one h).2.2⟩⟩, i.2.2⟩
 intro g
 obtain ⟨x, w, m⟩ := mem_iUnion₂.mp g
 exact not_mem_radialImage_of_direction_ne C h n' (fun u => n (u.symm ▸ w)) m

lemma thickenedChart_diffeoOn (v : ContainsSiteDirections C P) : DiffeoOn (thickenedChart C)
    (radialParameters P) :=
 (polarMap_diffeoOn.mono (fun _ (h : _ ∈ radialParameters P) => h.1.1)).join
   (C.diffeoOn_compl_centers.prodMap (DiffeoOn.id univ)) (fun _ i => ⟨(thickenedChart_avoids_spine C v i).1, trivial⟩)

lemma thickenedChart_map (v : ContainsSiteDirections C P) : MapsTo (thickenedChart C)
    (radialParameters P) C.zeroSection :=
 fun _ i => ⟨(thickenedChart_avoids_spine C v i).2.1.1, (thickenedChart_avoids_spine C v i).2.2⟩

lemma thickenedChart_image (v : ContainsSiteDirections C P) (n : 1 ∈ P) :
 thickenedChart C '' radialParameters P = (C.surface \ spine C P) ×ˢ {0} := by
 refine Subset.antisymm (image_subset_iff.mpr fun _ i =>
   ⟨(thickenedChart_avoids_spine C v i).2.1, (thickenedChart_avoids_spine C v i).2.2⟩) ?_
 rintro ⟨x, w⟩ ⟨h, rfl⟩
 obtain ⟨y, j, rfl⟩ := C.image_extendedPlaneChart_eq_compl_axes.ge ⟨h.1, fun m => h.2 (Or.inr m)⟩
 have p :∀ x ∈ P, C.extendedPlaneChart y ∉ radialImage C x := fun _ w u => h.2 (Or.inl
   (mem_iUnion₂.mpr ⟨_, w, u⟩))
 have l {x t} (e : ray x t = y) (u : x ∈ P) (t': t ∈ timeInterval) : False :=
   p x u (e ▸ extendedPlaneChart_mem_radialImage C (x := x) t' (e ▸ j.2))
 have q : ‖y‖ ∈ timeInterval := ⟨norm_nonneg _, mem_closedUnitDisk_iff.mp j.1⟩

 refine ⟨(‖y‖, radialDirection y, 0),
   ⟨⟨norm_pos_iff.mpr (fun e => l (by simp [ray, e] : ray 1 0 = y) n zero_mem_timeInterval), q.2⟩,
    (fun u => l (scale_radialDirection y) u q), rfl⟩,?_⟩
 simp [thickenedChart, polarMap, ray]

lemma compression_to_spine (f : P.Finite) (v : ContainsSiteDirections t.sites P) (n : 1 ∈ P) :
   Compression t.image (t.parametrization '' spine t.sites P) := by

 have k : (t.chart ∘ thickenedChart t.sites) '' radialParameters P =
         t.image \ t.parametrization '' spine t.sites P := by
    rw [image_comp, thickenedChart_image _ v n, FramedSurface.image, ←t.embeddingOn_parametrization.injOn.image_sdiff_subset (spine_subset_surface t.sites P)]
    ext
    refine ⟨?_,?_⟩
    · rintro ⟨⟨x, w⟩, ⟨u, j⟩, rfl⟩
      cases j
      exact ⟨_, u, rfl⟩
    rintro ⟨x, i, rfl⟩; exact ⟨(x, 0), ⟨i, rfl⟩, rfl⟩
 have u := spine_subset_surface t.sites P
 refine compression_of_radial_parametrization t.isCompact_image ((isCompact_spine _ f).image_of_continuousOn (t.continuousOn_parametrization.mono u))
    (image_mono u) ((thickenedChart_diffeoOn _ v).join t.diffeoOn (thickenedChart_map _ v)) ?_ k
 intro z i
 have G := (thickenedChart_diffeoOn _ v).smoothAt _ i
 have E := eventually_mem_image_iff t.diffeoOn t.sites.isCompact_zeroSection (thickenedChart_map _ v i)
 rw [FramedSurface.image_eq]

 have d : ContinuousAt (fun y => (polarMap y).1) z := (polarMap_diffeoOn.smoothAt _ i.1.1).continuousAt.fst
 filter_upwards[G.continuousAt.eventually E,
    d.eventually (t.sites.finite_siteCenters.isClosed.isOpen_compl.eventually_mem (thickenedChart_avoids_spine t.sites v i).1),
    (continuousAt_snd.fst.eventually (f.isClosed.isOpen_compl.eventually_mem i.2.1)),
    continuousAt_fst.eventually (lt_mem_nhds i.1.1)]
    with y e j h g

 have q : HandleSites.extendedPlaneChart t.sites (polarMap y).1 ∈ t.sites.surface ↔ y.1 ≤ 1 :=
    (t.sites.mem_filling_iff_norm_le_one j).2.1.trans (by rw [show ‖(polarMap y).1‖= _ from norm_fromPolar (q := (y.2.1, y.1)) g.le])
 exact e.trans (and_congr q (and_iff_right h).symm)

lemma image_axisCircles : t.parametrization '' t.sites.axisCircles = ⋃i, outgoingCircle t i := by
 simp_rw[outgoingCircle, FramedCircle.image_eq_range_circle, t.circle_outgoingBoundary, range_comp]
 ext
 refine ⟨?_,?_⟩
 · rintro ⟨x, d, rfl⟩
   obtain ⟨_, p, r, u, e⟩ := t.sites.axisCircles_iff.mp d
   exact mem_iUnion.mpr ⟨(⟨_, p⟩, r), _, ⟨_, e⟩, rfl⟩
 intro h
 obtain ⟨⟨p, r⟩, x, ⟨u, j⟩, v⟩ := mem_iUnion.mp h
 exact ⟨_, t.sites.axisCircles_iff.mpr ⟨_, p.prop, r, u, j⟩, v⟩

lemma boundary_mem_radialImage {x : unitCircle} : C.boundaryCircle x ∈ radialImage C x := by
 have u := C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr (unitSphere.unit x)))
 have v : ray x 1 = x.val := by simp[ray]
 change C.planeInclusion x.val ∈ _
 exact C.extendedPlaneChart_eq_planeInclusion u ▸ v ▸ extendedPlaneChart_mem_radialImage C (x := x) one_mem_timeInterval (v ▸ C.planeChartSource_avoids_centers u)

theorem compress_surface : SurfaceCompression := by
 intro t M h f
 let P := insert 1 (radialDirection '' t.sites.siteCenters ∪ t.attachingBoundary.circle ⁻¹' M)
 have p : P.Finite := ((t.sites.finite_siteCenters.image _).union (f.preimage t.attachingBoundary.injective_circle.injOn)).insert 1
 have n : radialImages t.sites P ⊆ t.sites.surface := radialImages_subset_surface ..
 refine ⟨_, (isCompact_radialImages _ p).image_of_continuousOn (t.continuousOn_parametrization.mono n),
    radialImages_hasGraphNeighborhood p,?_,?_,?_⟩
 · rw[t.attachingBoundary.image_eq_range_circle] at h
   intro x m
   obtain ⟨z, rfl⟩ := h m
   exact ⟨_, mem_iUnion₂.mpr ⟨z, Or.inr (Or.inr m), boundary_mem_radialImage t.sites⟩, rfl⟩

 · have j := (finite_radialImages_inter_axes _ p).image t.parametrization
   rw[t.embeddingOn_parametrization.injOn.image_inter n (t.sites.axisCircles_subset_interior.trans sdiff_subset), image_axisCircles] at j
   exact fun i => j.subset (inter_subset_inter_right _ (subset_iUnion _ i))
 have k := compression_to_spine t p (fun _ v => Or.inr (Or.inl v)) (mem_insert ..)
 rw [spine, image_union, image_axisCircles] at k
 exact k

theorem compress_tower : TowerModel.CompressionCriterion :=
    compress_tower_of_surface_and_collar compress_surface exists_collarCompression

end DifferentialTopology.Handles.SurfaceSpine

end

end

end OAI
