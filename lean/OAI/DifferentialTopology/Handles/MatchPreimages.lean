module

public import OAI.DifferentialTopology.Handles.MoveFiniteSet

namespace OAI

@[expose] public section

/-! Matching the two points at each slit with the preimages of actual double points. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def openHemisphere : Set modelSphere := splitSphere.stereographic '' ball 0 1
lemma isOpen_hemisphere : IsOpen openHemisphere :=
   (splitSphere.diffeoOn_stereographic.mono (subset_univ _)).image isOpen_ball
lemma preconnected_hemisphere : IsPreconnected openHemisphere :=
    (convex_ball _ _).isPreconnected.image _
   (splitSphere.diffeoOn_stereographic.cont.mono (subset_univ _))
lemma localDim_modelSphere (x : modelSphere) : localDim x = 2 :=
 (modelOrientation.height _).trans Complex.finrank_real_complex

/-- An immersion problem to resolve on the southern-capped sphere. -/
structure ImmersionWithDoublePoints (f : modelSphere → complexTwoSpace) : Prop where
 immersionAt : ∀ x, ImmersionAt f x
 transversePairs : ∀ x y, x ≠ y → f x = f y → x ∈ openHemisphere ∧ TransverseAt f f x y ∧
          ∀ z, f z = f x → z = x ∨ z = y

def doublePoints (f : modelSphere → complexTwoSpace) : Set complexTwoSpace :=
 {w|∃ x y, x ≠ y ∧ f x = w ∧ f y = w}

variable {f : modelSphere → complexTwoSpace} {w v : complexTwoSpace}

lemma ImmersionWithDoublePoints.finite_doublePoints (h : ImmersionWithDoublePoints f) :
    (doublePoints f).Finite := by
 have c := transverseAt_self_finite isCompact_univ (fun x _ => h.immersionAt x)
   (fun x _ y _ n e => ⟨by rw[localDim_modelSphere, localDim_modelSphere, localDim_complexTwoSpace], (h.transversePairs x y n e).2.1⟩)
 refine (c.image (f ∘ Prod.fst)).subset ?_
 rintro _ ⟨x, y, n, rfl, u⟩
 exact ⟨(x, y), ⟨⟨trivial, trivial⟩, n, u.symm⟩, rfl⟩

/-- 2 options. -/
def choosePair {X : Type} (u v : X) : Bool → X := fun b => if b then u else v

variable {X : Type}
lemma injective_choosePair {u v : X} (n : u ≠ v) : Injective (choosePair u v) := by
 rintro (i|i) (j|j) <;> simp[choosePair, n, Ne.symm n]

def SlitCompactification.slitEndpoints (l : SlitCompactification) (x : ScaledDisk× Bool) :
    modelSphere :=
  choosePair (l.positiveChart x.1 0) (l.negativeChart x.1 0) x.2

lemma SlitCompactification.slitEndpoint_mem_doubleDisk (l : SlitCompactification)
    {p : ScaledDisk} (b : Bool) :
    l.slitEndpoints (p, b) ∈ splitSphere.stereographic '' p.doubleDisk := by
 cases b
 · exact mem_image_of_mem _ (p.parametrize_mem_doubleDisk (l.contained.2.le.trans (by norm_num)))
 exact mem_image_of_mem _ (p.parametrize_mem_doubleDisk (l.contained.1.le.trans (by norm_num)))

lemma SlitCompactification.slitEndpoints_mapsTo (l : SlitCompactification) (C : HandleSites) :
    MapsTo l.slitEndpoints (C.sites ×ˢ univ) openHemisphere :=
  fun w p => image_mono (C.contained _ p.1) (l.slitEndpoint_mem_doubleDisk w.2)

lemma SlitCompactification.slitEndpoints_injOn (l : SlitCompactification) (C : HandleSites) :
    InjOn l.slitEndpoints (C.sites ×ˢ univ) := by
 rintro ⟨p, b⟩ ⟨i,-⟩ ⟨q, a⟩ ⟨j,-⟩ e
 cases C.disjoint.elim i j (fun h => by
    have := disjoint_image_of_injective splitSphere.stereographic_inj h
    exact disjoint_left.mp this (l.slitEndpoint_mem_doubleDisk b) (e.symm ▸ l.slitEndpoint_mem_doubleDisk a))
 cases injective_choosePair (l.distinct_chart_centers p) e
 rfl

lemma ImmersionWithDoublePoints.enumerate_doublePoint_fiber (h : ImmersionWithDoublePoints f)
    (i : w ∈ doublePoints f) :
    ∃ r : Bool → modelSphere, Injective r ∧ (∀ b, r b ∈ openHemisphere ∧ f (r b) = w) ∧
            ∀ x, f x = w → x ∈ range r := by
  obtain ⟨x, y, n, a, b⟩ := i
  have e := a.trans b.symm
  refine ⟨choosePair x y, injective_choosePair n, fun z =>?_, fun j p =>?_⟩
  · cases z
    · exact ⟨(h.transversePairs _ _ n.symm e.symm).1, b⟩
    exact ⟨(h.transversePairs _ _ n e).1, a⟩
  rcases (h.transversePairs _ _ n e).2.2 j (p.trans a.symm) with rfl|rfl
  · exact ⟨true, rfl⟩
  exact ⟨false, rfl⟩

/-- Resolution indices. -/
structure MatchedSites (f:modelSphere→complexTwoSpace)(l:SlitCompactification)(C:HandleSites)(k:ScaledDisk→complexTwoSpace)(e:modelSphere≃ₜmodelSphere):Prop where
   isotopy : IsAmbientIsotopyEnd e openHemisphere
   bijOn : BijOn k C.sites (doublePoints f)
   endpointMatching : ∀ p ∈ C.sites,∀ b, f (e (l.slitEndpoints (p, b))) = k p
   localAgreement : ∀ p ∈ C.sites,∀ x, f x = k p → ∃ b, e (l.slitEndpoints (p, b)) = x

lemma ImmersionWithDoublePoints.exists_matchedSites (h : ImmersionWithDoublePoints f)
    (l : SlitCompactification) :
    ∃ C k e, MatchedSites f l C k e := by
 obtain ⟨C, k, d⟩ := exists_handleSites_indexed_by h.finite_doublePoints
 choose! u m n g using fun w =>@ImmersionWithDoublePoints.enumerate_doublePoint_fiber f w h

 let r : ScaledDisk× Bool → modelSphere := fun w => u (k w.1) w.2
 have y : InjOn r (C.sites ×ˢ univ) := by
    rintro ⟨p, b⟩ ⟨i,-⟩ ⟨q, t⟩ ⟨j,-⟩ s
    have a := d.mapsTo i
    cases d.injOn i j ((n _ a b).2.symm.trans ((congrArg f s).trans (n _ (d.mapsTo j) t).2))
    exact Prod.ext rfl (m _ a s)
 obtain ⟨e, t, o⟩ := ambientIsotopy_finite localDim_modelSphere le_rfl isOpen_hemisphere preconnected_hemisphere
    (C.finite.prod finite_univ) (l.slitEndpoints_mapsTo C)
    (fun w x => (n _ (d.mapsTo x.1) w.2).1) (l.slitEndpoints_injOn C) y
 refine ⟨_, _, _, t, d, fun p i b =>
   (congrArg f (o _ (show (p, b) ∈ _ from ⟨i, trivial⟩))).trans (n _ (d.mapsTo i) b).2,
   fun p i x w =>?_⟩
 obtain ⟨b, z⟩ := g _ (d.mapsTo i) x w
 exact ⟨b, (o _ ⟨i, trivial⟩).trans z⟩

variable {l:SlitCompactification}{C:HandleSites}{k:ScaledDisk→complexTwoSpace}{e:modelSphere≃ₜmodelSphere}{U:Set complexTwoSpace}

namespace MatchedSites
variable (a : MatchedSites f l C k e)

include a

lemma cylinder_resolution_coordinates (h : ImmersionWithDoublePoints f) (p : ScaledDisk)
    (i : p ∈ C.sites) :
    ∃g:ambientSelfMap,LocalDiffeoAt g 0 ∧ g 0=k p ∧ ∀ᶠs in 𝓝 (0:ℝ),∀u,s≠0→
      (f ∘ e ∘ l.gluedMap C) (C.cylinderMap p (u, s)) = g (resolutionCylinder 0 (u, s)) := by
 obtain ⟨w, r, v, d⟩ :=
   (h.transversePairs (e (l.positiveChart p 0)) (e (l.negativeChart p 0))
    (fun s => l.distinct_chart_centers p (e.injective s)) ((a.endpointMatching p i true).trans (a.endpointMatching p i false).symm)).2.1.exists_product_chart
     (by rw[localDim_modelSphere, localDim_modelSphere, localDim_complexTwoSpace])
 let b := Prod.map (⇑e ∘ l.positiveChart p) (⇑e ∘ l.negativeChart p)
 have g : LocalDiffeoAt b 0 := LocalDiffeoAt.prodMap ((l.positiveChart_localDiffeoAt _).join (a.isotopy.diffeo.localDiffeoAt _))
     ((l.negativeChart_localDiffeoAt _).join (a.isotopy.diffeo.localDiffeoAt _))
 refine ⟨w ∘ b ∘ diagonalCoordinates, (diagonalCoordinates_localDiffeoAt 0).join (h := w ∘ b) ?_,?_,?_⟩
 · rw [diagonalCoordinates_zero]; exact g.join r
 · rw[comp_apply, comp_apply, diagonalCoordinates_zero]
   exact (v _).trans (a.endpointMatching p i true)

 filter_upwards [l.gluedMap_cylinder_formula C i] with s z u m
 simp only [comp_apply]
 rcases lt_or_gt_of_ne m with t|t
 · rw[(z u).2.2 t, diagonalCoordinates_left u t.le]; exact (d _).symm
 rw[(z u).2.1 t, diagonalCoordinates_right u t.le]; exact (v _).symm

lemma avoids_doublePoints_off_slits {z : C.ambientSurface} (n : z ∉ C.slits) {p} (i : p ∈ C.sites) :
    f (e (l.gluedMap C z)) ≠ k p := by
 intro t
 obtain ⟨b, u⟩ := a.localAgreement p i _ t
 cases b
 · exact (l.gluedMap_avoids_centers C i n).2 (e.injective u.symm)
 exact (l.gluedMap_avoids_centers C i n).1 (e.injective u.symm)

lemma embeddingOn_compl_slits (h : ImmersionWithDoublePoints f) : EmbeddingOn
    (f ∘ e ∘ l.gluedMap C) C.slitsᶜ := by
 refine ⟨fun x j => ImmersionAt.join
    (((l.diffeoOn C).localDiffeoAt _ j).join (a.isotopy.diffeo.localDiffeoAt _)).toImmersionAt (h.immersionAt _),?_⟩
 intro x i y u w
 by_contra n
 have d : f (e (l.gluedMap C x)) ∈ doublePoints f :=
    ⟨_, _, fun r => n ((l.diffeoOn C).injOn i u (e.injective r)), rfl, w.symm⟩
 obtain ⟨p, j, z⟩ := a.bijOn.surjOn d
 exact a.avoids_doublePoints_off_slits i j z.symm

lemma exists_slitEmbedding (h : ImmersionWithDoublePoints f)
    (b :∀ y ∈ doublePoints f, U ∈ 𝓝 y) : ∃ χ, SlitEmbedding (f ∘ e ∘ l.gluedMap C) χ U := by
 choose! g s r t using a.cylinder_resolution_coordinates h
 exact ⟨g, a.embeddingOn_compl_slits h, s,
   fun _ i _ j e => a.bijOn.injOn i j ((r _ i).symm.trans (e.trans (r _ j))),
   fun p j x k => by rw [r p j]; exact a.avoids_doublePoints_off_slits k j,
   fun p i => by rw [r p i]; exact b _ (a.bijOn.mapsTo i), t⟩
end MatchedSites

structure EmbeddedCaps (f : modelSphere → complexTwoSpace) (U : Set complexTwoSpace) {C : HandleSites}
    (g : C.ambientSurface → complexTwoSpace) (d : ScaledDisk → ℂ → complexTwoSpace) : Prop where
 surfaceEmbedding : EmbeddingOn g univ
 capEmbeddings : ∀ p ∈ C.sites, EmbeddingOn (d p) closedUnitDisk
 disjointCaps : C.sites.PairwiseDisjoint (fun p => d p '' closedUnitDisk)
 intersections : ∀ p ∈ C.sites,∀ x,∀ z ∈ closedUnitDisk, g x = d p z →∃ u : unitCircle, x = C.generatingCircle p .first u ∧ z = u.val
 framedCaps : ∀ p ∈ C.sites,∃ j : C.ambientSurface× ℂ → complexTwoSpace, (∀ u, ThickeningAt j g (C.generatingCircle p .first u)) ∧
       ∀ z : ℂ, j (C.generatingCircle p .first (radialDirection z), ↑(1-‖z‖)) = d p z
 exterior_eq : g ∘ C.sphereInclusion=ᶠ[𝓝ˢ openHemisphereᶜ] f
 interiorSubset : MapsTo g C.interior U
 caps_mapTo : ∀ p ∈ C.sites, MapsTo (d p) closedUnitDisk U

-- relative transfer
lemma HandleSites.hemisphere_compl_subset_source (C : HandleSites) :
    openHemisphereᶜ ⊆ C.sphereChartSource := by
   rintro w h

   rintro ⟨x, i, rfl⟩
   have y : x ∈ (ball 0 1)ᶜ := fun e => h (mem_image_of_mem _ e)
   exact i (C.puncturedPlane_subset_chart ((mem_of_mem_nhds (nhds_le_nhdsSet y C.puncturedPlane_mem_nhds_exterior))))

lemma HandleSites.sphereInclusion_avoids_interior (C : HandleSites) :
    MapsTo C.sphereInclusion openHemisphereᶜ C.interiorᶜ := by
   rintro w h ⟨a, n⟩
   have i := C.hemisphere_compl_subset_source h
   rcases C.mem_surface_iff.mp a with ⟨x, b, e⟩|⟨p, s, t, d, e⟩
   · cases C.diffeoOn_sphereInclusion.injOn i (C.sphereChartSource_stereographic.mpr (C.puncturedDisk_subset_chart b)) e.symm
     exact h (mem_image_of_mem _ (mem_ball_zero_iff.mpr
       ((C.planeInclusion_mem_interior_iff (C.puncturedDisk_subset_chart b)).mp ⟨a, n⟩)))
   obtain ⟨x, u, rfl, _⟩ := C.exists_seam_parametrization s i (puncturedTorus_subset_chart d)
      ((C.sphere_eq_torus_iff s i (puncturedTorus_subset_chart d)).mp e.symm)
   exact h (mem_image_of_mem _ (C.contained _ s (p.parametrize_mem_doubleDisk u.2.le)))

variable {g : C.ambientSurface → complexTwoSpace} {d : ScaledDisk → ℂ → complexTwoSpace}

lemma EmbeddedResolution.embeddedCaps_of_resolution
    (s : EmbeddedResolution (f ∘ e ∘ l.gluedMap C) U g d)
    (r : IsAmbientIsotopyEnd e openHemisphere) (i : MapsTo f openHemisphere U) :
    EmbeddedCaps f U g d := by
 refine ⟨s.surfaceEmbedding, s.capEmbeddings, s.disjointCaps, s.intersections, s.framedCaps,?_,?_, s.caps_mapTo⟩
 · rw [Filter.EventuallyEq]
   apply eventually_nhdsSet_iff_forall.mpr
   intro x h
   have m := C.hemisphere_compl_subset_source h
   filter_upwards [r.germ.filter_mono (nhds_le_nhdsSet h),
      C.open_sphereChartSource.eventually_mem m,
      (C.diffeoOn_sphereInclusion.smoothAt x m).continuousAt.eventually (s.agreesOutside _ (C.sphereInclusion_avoids_interior h))] with y a b c
   exact c.trans (by simp [l.from_sphereInclusion b]; exact congrArg f a)
 intro x h
 rcases s.containment x h with a|⟨w, m⟩
 · exact a
 exact m.symm ▸ i (r.mapsTo_support (l.gluedMap_mem_unit_chart C w h))

lemma ImmersionWithDoublePoints.exists_embeddedCaps (h : ImmersionWithDoublePoints f)
    (i : MapsTo f openHemisphere U)
    (o : IsOpen U) :
    ∃ C g d, EmbeddedCaps f U (C := C) g d := by
 obtain ⟨l⟩ := show Nonempty SlitCompactification by infer_instance
 obtain ⟨C, k, e, w⟩ := h.exists_matchedSites l
 obtain ⟨χ, t⟩ := w.exists_slitEmbedding h (U := U) (by
    rintro _ ⟨x, y, n, rfl, b⟩
    exact o.mem_nhds (i (h.transversePairs _ _ n b.symm).1))
 obtain ⟨_, _, u⟩ := t.exists_embeddedResolution
 exact ⟨_, _, _, u.embeddedCaps_of_resolution w.isotopy i⟩

end DifferentialTopology.Handles

end

end

end OAI
