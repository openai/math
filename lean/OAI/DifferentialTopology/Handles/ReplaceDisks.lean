module

public import OAI.DifferentialTopology.Handles.IsolateCollars

namespace OAI

@[expose] public section

/-! Simultaneous replacements. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace LocalResolution
variable {C : HandleSites} {f : C.ambientSurface → complexTwoSpace} {χ : ScaledDisk → ambientSelfMap} {U : Set complexTwoSpace} {p q : ScaledDisk} {r t : ℝ}
variable (a : LocalResolution f χ U r t)

def resolvedRegion (C : HandleSites) (t : ℝ) : Set C.ambientSurface :=
    ⋃p ∈ C.sites, C.cylinderMap p '' closedStrip t
open Classical in
def resolutionMap (_a : LocalResolution f χ U r t) (x : C.ambientSurface) : complexTwoSpace :=
 if h :∃ y : ScaledDisk× openCylinder, y.1 ∈ C.sites ∧ y.2 ∈ closedStrip t ∧ C.cylinderMap y.1 y.2 = x then χ h.choose.1 (resolutionCylinder t h.choose.2) else f x

def capChart (_a : LocalResolution f χ U r t) (p : ScaledDisk) : ℂ → complexTwoSpace :=
    χ p ∘ capParam t

include a

lemma radius_pos : 0<r := a.pos.trans a.lt_radius
lemma closedStrip_subset_openStrip : closedStrip t ⊆ openStrip r := fun x (h : |x.2| ≤ t) => h.trans_lt a.lt_radius
lemma closedStrip_mono : closedStrip t ⊆ closedStrip r := fun x (h : |x.2| ≤ t) => h.trans a.lt_radius.le
lemma isCompact_resolvedRegion : IsCompact (resolvedRegion C t) :=
 C.finite.isCompact_biUnion fun _p i => (isCompact_closedStrip t).image_of_continuousOn ((a.cylinderMap_diffeoOn i).cont.mono a.closedStrip_mono)

lemma stripExterior_avoids_resolution : C.stripExterior r ⊆ (resolvedRegion C t)ᶜ :=
    compl_subset_compl.mpr
 (iUnion₂_mono fun _ _ => image_mono a.closedStrip_subset_openStrip)

variable {x : C.ambientSurface} {b : openCylinder} {z : ℂ}

lemma eventuallyEq_off_resolvedRegion (u:x∉resolvedRegion C t):a.resolutionMap=ᶠ[𝓝 x]f:=
 (a.isCompact_resolvedRegion.isClosed.isOpen_compl.eventually_mem u).mono fun _ y => dite_eq_right
   (fun ⟨_, i, j, e⟩ => y (mem_iUnion₂.mpr ⟨_, i, _, j, e⟩))

lemma off_resolution_avoids_slits (u : x ∉ resolvedRegion C t) : x ∉ C.slits :=
 C.stripExterior_avoids_slits a.pos (compl_subset_compl.mpr
    (show (⋃p ∈ C.sites, C.cylinderMap p '' openStrip t) ⊆ resolvedRegion C t from
      iUnion₂_mono fun _ _ => image_mono (fun x (v : |x.2|<t) => v.le)) u)

lemma resolutionMap_on_cylinder (i : p ∈ C.sites) (h : b ∈ closedStrip r) :
    a.resolutionMap (C.cylinderMap p b) = χ p (resolutionCylinder t b) := by
 unfold resolutionMap
 split
 next m =>
    obtain ⟨k, l, e⟩ := m.choose_spec
    obtain ⟨r, s⟩ := a.cylinderMap_eq k i (a.closedStrip_mono l) h e
    rw [r, s]
 next n =>
    have v : t < |b.2| := lt_of_not_ge fun w => n ⟨(p, b), i, w, rfl⟩
    rw[(a.preimage _ i _ h).2 (abs_pos.mp (a.pos.trans v)), resolutionCylinder_of_cone a.pos v.le]

omit a in lemma openStrip_subset_closedStrip : openStrip r ⊆ closedStrip r := fun x (v :|x.2|<r) => v.le
lemma compactOpenNhds_openStrip (i : p ∈ C.sites) (u : b ∈ openStrip r) :
   a.resolutionMap ∘ C.cylinderMap p=ᶠ[𝓝 b] χ p∘resolutionCylinder t:=
 ((openStrip_open _).eventually_mem u).mono fun _ y => a.resolutionMap_on_cylinder i (openStrip_subset_closedStrip y)

lemma resolutionCylinder_mem_ball (h : b ∈ closedStrip r) :
    resolutionCylinder t b ∈ closedBall 0 (r+r) :=
 mem_closedBall_zero_iff.mpr ((norm_resolutionCylinder_le a.pos _).trans (add_le_add h a.lt_radius.le))

lemma capParam_mem_ball (h : z ∈ closedUnitDisk) : capParam t z ∈ closedBall 0 (r+r) :=
 mem_closedBall_zero_iff.mpr
    ((norm_capParam_le a.pos h).trans (by linarith [a.pos, a.lt_radius]))

lemma immersionAt (x : C.ambientSurface) : ImmersionAt a.resolutionMap x := by
 by_cases u : x ∈ resolvedRegion C t
 · obtain ⟨p, i, b, d, rfl⟩ := mem_iUnion₂.mp u
   have h : ImmersionAt (a.resolutionMap ∘ C.cylinderMap p) b :=
    (((resolutionCylinder_embeddingOn a.pos).immersionAt b trivial).join
       ((a.diffeoOn_charts _ i).localDiffeoAt _ (a.resolutionCylinder_mem_ball (a.closedStrip_mono d))).toImmersionAt).congrNear
           (a.compactOpenNhds_openStrip i (a.closedStrip_subset_openStrip d))
   obtain ⟨g, j⟩ := ((a.cylinderMap_diffeoOn i).localDiffeoAt _ (a.closedStrip_mono d)).inverseGerms
   exact (j.flip.immersionAt.join (j.leftInverse_apply.symm ▸ h : ImmersionAt (a.resolutionMap ∘ C.cylinderMap p) _)).congrNear
        (j.rightInverseNear.mono fun _ e => congrArg a.resolutionMap e.symm)
 exact (a.embeddingAway.immersionAt x (a.off_resolution_avoids_slits u)).congrNear (a.eventuallyEq_off_resolvedRegion u)

/-- Isolate contacts with χ applied to the moving neighborhood. -/
lemma exists_cylinder_preimage (i : p ∈ C.sites) {w} (m :‖w‖ ≤ t+t) (e : a.resolutionMap x = χ p w) :
    ∃ b, x = C.cylinderMap p b ∧ resolutionCylinder t b = w := by
 have v : x ∉ C.stripExterior r := fun h => a.avoids _ i _ h _ m ((a.eventuallyEq_off_resolvedRegion (a.stripExterior_avoids_resolution h)).eq_of_nhds.symm.trans e)
 obtain ⟨q, j, b, h, rfl⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp v)
 have n := a.resolutionCylinder_mem_ball (openStrip_subset_closedStrip h)
 have u := mem_closedBall_zero_iff.mpr (m.trans (add_le_add a.lt_radius.le a.lt_radius.le))
 rw[a.resolutionMap_on_cylinder j (openStrip_subset_closedStrip h)] at e
 cases unique_closest_chart j i (a.mapsTo _ j n).1 (e.symm ▸ (a.mapsTo _ i u).1)
 exact ⟨_, rfl, (a.diffeoOn_charts _ j).injOn n u e⟩

lemma resolutionMap_injective_of_mem {y : C.ambientSurface} (v : y ∈ resolvedRegion C t)
    (e : a.resolutionMap x = a.resolutionMap y) : x = y := by
 obtain ⟨p, i, b, d, rfl⟩ := mem_iUnion₂.mp v
 obtain ⟨_, rfl, s⟩ := a.exists_cylinder_preimage i ((norm_resolutionCylinder_le a.pos b).trans
     (add_le_add d le_rfl)) (e.trans (a.resolutionMap_on_cylinder i (a.closedStrip_mono d)))
 cases (resolutionCylinder_embeddingOn a.pos).injOn trivial trivial s
 rfl

lemma embeddingOn : EmbeddingOn a.resolutionMap univ := by
 refine ⟨fun x _ => a.immersionAt x,?_⟩
 intro x _ y _ e
 by_cases v : x ∈ resolvedRegion C t
 · exact (a.resolutionMap_injective_of_mem v e.symm).symm
 by_cases u : y ∈ resolvedRegion C t
 · exact a.resolutionMap_injective_of_mem u e
 rw[(a.eventuallyEq_off_resolvedRegion v).eq_of_nhds, (a.eventuallyEq_off_resolvedRegion u).eq_of_nhds] at e
 exact a.embeddingAway.injOn (a.off_resolution_avoids_slits v) (a.off_resolution_avoids_slits u) e

lemma resolution_meets_cap_on_boundary (i : p ∈ C.sites) (h : z ∈ closedUnitDisk)
    (e : a.resolutionMap x = a.capChart p z) :
  ∃ u : unitCircle, x = C.generatingCircle p .first u ∧ z = u.val := by
 obtain ⟨⟨u, s⟩, rfl, g⟩ := a.exists_cylinder_preimage i ((norm_capParam_le a.pos h).trans (le_add_of_nonneg_right a.pos.le)) e
 obtain ⟨w, d⟩ := on_circle_of_resolutionCylinder_eq_capParam a.pos g
 change s = 0 at w
 subst s
 exact ⟨_, C.cylinderMap_zero p u, d⟩

lemma capChart_embeddingOn (i : p ∈ C.sites) : EmbeddingOn (a.capChart p) closedUnitDisk :=
   ((capParam_embeddingOn a.pos).mono (subset_univ _)).join ((a.diffeoOn_charts _ i).embeddingOn)
     (fun _ => a.capParam_mem_ball)

lemma capChart_mapsTo_region (i : p ∈ C.sites) : MapsTo (a.capChart p) closedUnitDisk
    (closestChartRegion C χ p ∩ U) :=
 fun _ u => a.mapsTo _ i (a.capParam_mem_ball u)

lemma caps_pairwise_disjoint : C.sites.PairwiseDisjoint (fun p => a.capChart p '' closedUnitDisk) :=
 fun _ i _ j w => disjoint_left.mpr fun _ ⟨_, h, e⟩ ⟨_, k, g⟩ =>
   w (unique_closest_chart i j (e ▸ (a.capChart_mapsTo_region i h).1) (g ▸ (a.capChart_mapsTo_region j k).1))

lemma thickening (i : p ∈ C.sites) :
    ∃ j : C.ambientSurface× ℂ → complexTwoSpace, (∀ u, ThickeningAt j a.resolutionMap (C.generatingCircle p .first u)) ∧
      ∀ z : ℂ, j (C.generatingCircle p .first (radialDirection z), ↑(1-‖z‖)) = a.capChart p z := by
 obtain ⟨g, h⟩ := (a.cylinderMap_diffeoOn i).embeddingOn.exists_leftInverseGerms (isCompact_closedStrip _)
 let u (v : unitCircle) : (v, (0 : ℝ)) ∈ openStrip r := by simpa [openStrip] using a.radius_pos
 have e (v) : InverseGerms (C.cylinderMap p) g (v, 0) := (h _ (openStrip_subset_closedStrip (u v))).inverseGerms_of_dim_eq (C.localDiffeoAt_cylinderMap p i v).same
 refine ⟨(χ p ∘ thickenedResolution t) ∘ Prod.map g id, fun v =>?_,?_⟩
 · rw [←C.cylinderMap_zero]
   have x := ((thickenedResolution_thickening a.pos (v, 0)).join
      ((a.diffeoOn_charts _ i).localDiffeoAt _ (a.resolutionCylinder_mem_ball (openStrip_subset_closedStrip (u v))))).first (a.compactOpenNhds_openStrip i (u v)).symm
   have w : Prod.map g id (C.cylinderMap p (v, 0), 0) = ((v, 0), (0 : ℂ)) := by simp only [Prod.map_apply, (e v).leftInverse_apply, id]
   refine ⟨(LocalDiffeoAt.prodMap (e v).flip.localDiffeoAt (LocalDiffeoAt.id _)).join (w.symm ▸ x.localDiffeoAt),?_⟩
   have s : Tendsto g (𝓝 (C.cylinderMap p (v, 0))) (𝓝 (v, 0)) :=
        by simpa only [(e v).leftInverse_apply] using (e v).flip.smoothAt.continuousAt.tendsto
   filter_upwards [s.eventually x.agreesOnZero, (e v).rightInverseNear] with y h d
   exact h.trans (congrArg a.resolutionMap d)

 intro z
 simp only [comp_apply, Prod.map_apply, id_eq,←C.cylinderMap_zero, (e (radialDirection z)).leftInverse_apply, Complex.ofReal_sub, Complex.ofReal_one, thickenedResolution_eq_capParam a.pos]; rfl

end LocalResolution

variable {C : HandleSites}
/-- Resolution and the complementary framed disks. -/
structure EmbeddedResolution (f : C.ambientSurface → complexTwoSpace) (U : Set complexTwoSpace)
    (g : C.ambientSurface → complexTwoSpace)
    (d : ScaledDisk → ℂ → complexTwoSpace) : Prop where
 surfaceEmbedding : EmbeddingOn g univ
 capEmbeddings : ∀ p ∈ C.sites, EmbeddingOn (d p) closedUnitDisk
 disjointCaps : C.sites.PairwiseDisjoint (fun p => d p '' closedUnitDisk)
 intersections : ∀ p ∈ C.sites,∀ x,∀ z ∈ closedUnitDisk, g x = d p z → ∃ u : unitCircle, x = C.generatingCircle p .first u ∧ z = u.val
 framedCaps : ∀ p ∈ C.sites, ∃ j : C.ambientSurface× ℂ → complexTwoSpace, (∀ u, ThickeningAt j g (C.generatingCircle p .first u)) ∧
      ∀ z : ℂ, j (C.generatingCircle p .first (radialDirection z), ↑(1-‖z‖)) = d p z
 agreesOutside : ∀x∉C.interior,g=ᶠ[𝓝 x]f
 containment : ∀ x ∈ C.interior, (g x ∈ U) ∨ (x ∉ C.slits ∧ g x = f x)
 caps_mapTo : ∀ p ∈ C.sites, MapsTo (d p) closedUnitDisk U

variable {f : C.ambientSurface → complexTwoSpace} {χ : ScaledDisk → ambientSelfMap} {U : Set complexTwoSpace}

lemma SlitEmbedding.exists_embeddedResolution
    (m : SlitEmbedding f χ U) :∃ g d, EmbeddedResolution f U g d := by
 obtain ⟨_, t, a⟩ := m.exists_localResolution
 refine ⟨a.resolutionMap, a.capChart, a.embeddingOn, fun _ => a.capChart_embeddingOn, a.caps_pairwise_disjoint, fun _ i _ _ => a.resolution_meets_cap_on_boundary i,
    fun _ => a.thickening, fun x e => a.eventuallyEq_off_resolvedRegion (fun h => e ?_), ?_,
    fun _ i _ v => (a.capChart_mapsTo_region i v).2⟩
 · obtain ⟨p, i, z, k, rfl⟩ := mem_iUnion₂.mp h
   exact a.cylinderMap_mapsTo_interior i (a.closedStrip_mono k)
 intro x _
 by_cases e:x∈LocalResolution.resolvedRegion C t
 · obtain ⟨p, i, z, k, rfl⟩ := mem_iUnion₂.mp e
   rw[a.resolutionMap_on_cylinder i (a.closedStrip_mono k)]; exact Or.inl (a.mapsTo _ i (a.resolutionCylinder_mem_ball (a.closedStrip_mono k))).2
 exact Or.inr ⟨a.off_resolution_avoids_slits e, (a.eventuallyEq_off_resolvedRegion e).eq_of_nhds⟩

end DifferentialTopology.Handles

end

end

end OAI
