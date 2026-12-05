module

public import OAI.DifferentialTopology.Handles.NormalFraming
public import OAI.DifferentialTopology.Handles.MatchPreimages

namespace OAI

@[expose] public section

/-! Framing after resolution, rel exterior. Thimble prescriptions. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def complementaryDisk := openHemisphereᶜ
lemma complementaryDisk_eq :
    complementaryDisk = splitSphere.reflect.stereographic '' closedUnitDisk := by
 rw [complementaryDisk, openHemisphere, OrthogonalSplit.open_cap, show closedUnitDisk = closedBall (0 : ℂ) 1 from rfl,
   OrthogonalSplit.closed_cap]
 ext x
 simp [OrthogonalSplit.latitude]
lemma isCompact_complementaryDisk : IsCompact complementaryDisk :=
    isOpen_hemisphere.isClosed_compl.isCompact
lemma stereographic_mapsTo_complementaryDisk : MapsTo splitSphere.stereographic unitCircleSet complementaryDisk := fun _ u ⟨_, m, e⟩ =>
    (mem_ball_zero_iff.mp m).ne ((splitSphere.stereographic_inj e) ▸ mem_unitCircleSet.mp u)

lemma HandleSites.contracts_complementary_disk (C : HandleSites) :
  ∃ x ∈ C.sphereInclusion '' complementaryDisk, HomotopicOn (fun _ => x) id (C.sphereInclusion '' complementaryDisk) (C.sphereInclusion '' complementaryDisk) := by
 rw[complementaryDisk_eq,←image_comp]
 let f := C.sphereInclusion ∘ splitSphere.reflect.stereographic
 have a : EmbeddingOn f closedUnitDisk := ((splitSphere.reflect.diffeoOn_stereographic.embeddingOn.mono (subset_univ _)).join
   C.diffeoOn_sphereInclusion.embeddingOn) (fun _ w => C.hemisphere_compl_subset_source (show _ ∈ complementaryDisk from complementaryDisk_eq ▸ mem_image_of_mem _ w))
 obtain ⟨g, h⟩ := a.exists_leftInverseGerms isCompact_closedUnitDisk
 have z : (0 : ℂ) ∈ closedUnitDisk := by simp
 refine ⟨f 0, mem_image_of_mem _ z,?_⟩
 exact (((homotopicOn_star ((convex_closedBall 0 1).starConvex z)).join
    a.cont (mapsTo_image f closedUnitDisk)).comp (h := g) (S := f '' closedUnitDisk)
       (by rintro _ ⟨_, w, rfl⟩; exact (h _ w).inverseSmoothAt.continuousAt.continuousWithinAt)
       (by rintro _ ⟨_, w, rfl⟩; rwa [(h _ w).leftInverse_apply])
       (mapsTo_empty g ∅)).congrNear (fun _ _ => rfl)
       (by rintro _ ⟨_, w, rfl⟩; simp [(h _ w).leftInverse_apply])

variable {C : HandleSites} {f : modelSphere → complexTwoSpace} {g : C.ambientSurface → complexTwoSpace} {j : modelSphere × ℂ → complexTwoSpace}

lemma HandleSites.exterior_thickening (a:EmbeddingOn g univ)
    (h:g ∘ C.sphereInclusion =ᶠ[𝓝ˢ complementaryDisk]f)
    (t :∀ x ∈ complementaryDisk, ThickeningAt j f x) :
   ∃ w : C.ambientSurface× ℂ → complexTwoSpace, (∀ x, ThickeningAt w g x) ∧
       ∀x∈complementaryDisk, w ∘ Prod.map C.sphereInclusion id =ᶠ[𝓝 (x,0)]j:=by
 obtain ⟨v, z⟩ := exists_thickening C.orientation a
 have k := C.diffeoOn_sphereInclusion.mono C.hemisphere_compl_subset_source
 obtain ⟨b, l⟩ := k.embeddingOn.exists_leftInverseGerms isCompact_complementaryDisk
 let y := j ∘ Prod.map b id
 have d (x) (m : x ∈ complementaryDisk) : InverseGerms C.sphereInclusion b x :=
   (l x m).inverseGerms_of_dim_eq (k.localDiffeoAt _ m).same
 have p :∀ u ∈ C.sphereInclusion '' complementaryDisk, ThickeningAt y g u := by
   rintro _ ⟨x, m, rfl⟩
   have n := (d x m).leftInverse_apply
   have q : Prod.map b id (C.sphereInclusion x, (0 : ℂ)) = (x, 0) := by simp [n]
   refine ⟨(LocalDiffeoAt.prodMap (d x m).flip.localDiffeoAt (LocalDiffeoAt.id _)).join (by rw[q]; exact (t x m).localDiffeoAt),?_⟩

   have e := (t x m).agreesOnZero.trans (h.symm.filter_mono (nhds_le_nhdsSet m))
   filter_upwards [((show Tendsto b (𝓝 (C.sphereInclusion x)) (𝓝 x) by simpa only [n] using
      (d x m).inverseSmoothAt.continuousAt.tendsto).eventually e), (d x m).rightInverseNear] with s v q
   exact v.trans (congrArg g q)
 obtain ⟨u, gx, q⟩ := C.contracts_complementary_disk
 have d1 := (p u gx).invert (z u)
 have b1 := homotopicOn_frameTransition (fun x _ => z x) p gx q d1 rfl
 obtain ⟨w, n, l', _⟩ := thickeningAt_handle isCompact_univ (fun x _ => z x)
    (isCompact_complementaryDisk.image_of_continuousOn k.cont) p d1 (by rw [inter_univ]; exact b1)
 refine ⟨w, fun x => n x trivial, fun x m =>?_⟩
 have t := (l' _ (mem_image_of_mem _ m)).comp_tendsto
      ((k.smoothAt _ m |>.split (SmoothAt.id (0 : ℂ))).continuousAt)
 filter_upwards [t, continuous_fst.continuousAt.eventually (d x m).leftInverseNear] with s a b3
 exact a.trans (congrArg j (Prod.ext b3 rfl))

def HasFramedRim (C : HandleSites) (p : ScaledDisk) (w : C.ambientSurface× ℂ → complexTwoSpace)
    (h : ℂ → complexTwoSpace) : Prop :=
   ∀ x ∈ unitCircleSet, ThickeningAt (w ∘ C.outletChart p .first 1) h x

lemma HasFramedRim.congrNear {p : ScaledDisk} {w z : C.ambientSurface× ℂ → complexTwoSpace} {h}
    (a:HasFramedRim C p w h) (i:p∈C.sites)(s:∀v,w=ᶠ[𝓝 (C.generatingCircle p .first v,0)]z):
    HasFramedRim C p z h :=
  have u := C.relative_outlet_framing (⟨p, i⟩,.first) (a := (1 : unitCircle → unitCircle)) (by intro r; exact SmoothAt.const _ _) s
  fun _ x => (a _ x).congrNear (u.compactOpenNhds (attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp x, rfl⟩)).symm

variable {U : Set complexTwoSpace} {d : ScaledDisk → ℂ → complexTwoSpace}

namespace EmbeddedCaps
variable (b : EmbeddedCaps f U g d)
include b

lemma prescribe_rims_on_subset (k : C.ambientSurface× ℂ → complexTwoSpace)
    (h :∀ x, ThickeningAt k g x)
    {A : Set ScaledDisk} (i : A ⊆ C.sites) (m : A.Finite) :
    ∃ w, (∀ x, ThickeningAt w g x) ∧ SameBoundaryGerm (k ∘ C.thickenedBase) (w ∘ C.thickenedBase) ∧
       ∀ p ∈ A, HasFramedRim C p w (d p) := by
 induction A, m using Set.Finite.induction_on with
 | empty => exact ⟨_, h, SameBoundaryGerm.refl, by simp⟩

 | @insert p A n m rec =>
   have v : A ⊆ C.sites := (subset_insert _ _).trans i
   obtain ⟨l, h, g1, t⟩ := rec v
   have j : p ∈ C.sites := i (mem_insert ..)
   let R := C.boundary ∪ ⋃q ∈ A, range (C.generatingCircle q .first)
   obtain ⟨s, y, e⟩ := b.framedCaps p j
   obtain ⟨M, f1, u, a, c, w⟩ := C.prescribe_up_to_frame_change (R := R) h j .first y
     (C.isCompact_boundary.union (m.isCompact_biUnion
        (fun q p => isCompact_range
          (continuousOn_univ.mp (C.generatingCircle_embeddingOn (v p) _).cont))))
      (union_subset (by
         rintro x ⟨z, r, rfl⟩
         exact Or.inl (mem_image_of_mem _ (C.sphereChartSource_stereographic.mpr (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk r)))))
        (iUnion₂_subset <| by
          rintro q p _ ⟨r, rfl⟩
          exact Or.inr (C.generatingCircle_axisCircles (v p) _ _)))
      (by
        refine disjoint_left.mpr ?_
        intro x r t
        obtain ⟨z, nz, rfl⟩ := t
        rcases r with r|r
        · exact C.torusInclusion_boundary j nz r
        obtain ⟨q, hq, h, e⟩ := mem_iUnion₂.mp r
        cases (C.torusInclusion_eq (v hq) j (torusSlit_puncturedTorus (show TorusFactor.first.coordinateCircle h ∈ torusSlit from rfl)) nz e).1
        exact n hq)

   refine ⟨_, a, g1.trans ?_,?_⟩
   · apply eventually_nhdsSet_iff_forall.mpr
     rintro _ ⟨v, rfl⟩
     have n := C.thickenedBase_diffeoOn.smoothAt _ (show circleInPlane v ∈ _ from ⟨C.unitCircle_subset_puncturedDisk v.property, rfl⟩)
     have z := c _ (show C.planeInclusion v.val ∈ R from Or.inl (mem_image_of_mem _ v.property))
     exact z.symm.comp_tendsto n.continuousAt

   rintro q (rfl|m1)
   · intro x o
     let E := C.outletChart q .first 1
     have n := (C.outletChart_diffeoOn .first j (a := (1 : unitCircle → unitCircle)) (fun _ => SmoothAt.const ..)).localDiffeoAt
           (x, 0) (attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp o, rfl⟩)
     have r : E (x, 0) = (C.generatingCircle q .first (radialDirection x), 0) := by simp [E, HandleSites.outletChart_base, mem_unitCircleSet.mp o]
     refine ⟨n.join (show LocalDiffeoAt u (E (x, 0)) from r.symm ▸ (a _).localDiffeoAt),?_⟩
     filter_upwards [(SmoothAt.continuousAt ((SmoothAt.id x |>.mk (SmoothAt.const _ (0 : ℂ))).thenComp n.smoothAt)).eventually
        (r.symm ▸ w (radialDirection x))] with z hz
     refine hz.trans ?_
     change s ((E (z, 0)).fst, M (E (z, 0)).snd) = d _ z
     dsimp only [E]; rw[HandleSites.outletChart_base, TorusFactor.signedDistance]
     rcases f1 with rfl|h1
     · simpa using e z
     cases (mem_singleton_iff.mp h1)
     simpa using e z
   exact (t q m1).congrNear (v m1) (fun v =>
     (c _ (Or.inr (mem_iUnion₂.mpr ⟨_, m1, v, rfl⟩))).symm)

lemma prescribe_all_rims (h :∀ x ∈ complementaryDisk, ThickeningAt j f x) :
   ∃ w, (∀ v, ThickeningAt w g v) ∧
     SameBoundaryGerm (j ∘ Prod.map splitSphere.stereographic id) (w ∘ C.thickenedBase) ∧ ∀ p ∈ C.sites, HasFramedRim C p w (d p) := by
 obtain ⟨k, q, s⟩ := HandleSites.exterior_thickening b.surfaceEmbedding b.exterior_eq h
 obtain ⟨_, a, c, d⟩ := b.prescribe_rims_on_subset k q Subset.rfl C.finite
 have r : SameBoundaryGerm (j ∘ Prod.map splitSphere.stereographic id) (k ∘ C.thickenedBase) := by
    apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, rfl⟩
    exact (s _ (stereographic_mapsTo_complementaryDisk x.property)).symm.comp_tendsto
       ((splitSphere.smoothAt_stereographic x.val).split (SmoothAt.id 0)).continuousAt
 exact ⟨_, a, r.trans c, d⟩

end EmbeddedCaps

end DifferentialTopology.Handles

end

end

end OAI
