module

public import OAI.DifferentialTopology.Handles.CommonExterior.Radii

/-!
Normalizing the attaching collar and transporting a disk filling back to the original
coordinates.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.CommonExterior
open GeometricTopology.InvarianceOfDomain Point GeometricTopology.TorusSubdivision GeometricTopology.TorusSubdivision.InitialBand
open GeometricTopology.TorusEmbedding (TorusParametrization compactify isOpenEmbedding_compactify squareCoordinates)
open scoped GeometricTopology.TorusSubdivision GeometricTopology.InvarianceOfDomain.Point OnePoint
open TowerModel

lemma exists_thickening {Q:complexTwoSpace→Prop}(h:∀ᶠx in 𝓝ˢ attachingCircle,Q x):
    ∃ d : ℝ, 0<d ∧∀ x ∈ closedAnnularBlock (1-d) (1+d) d, Q x := by
 obtain ⟨V, o, m, p⟩ := mem_nhdsSet_iff_exists.mp h
 obtain ⟨d, l, e⟩ := isCompact_attachingCircle.exists_cthickening_subset_open o m
 refine ⟨_, l, fun x v => p (e (mem_cthickening_of_dist_le _ _ _ _ (circleInPlane_attachingCircle (radialDirection x.1)) ?_))⟩
 rw[closedAnnularBlock_iff] at v
 rw[Prod.dist_eq, circleInPlane, max_le_iff]
 refine ⟨?_, by simpa using v.2.2⟩
 have t := unitSphere.unit (radialDirection x.1)
 change dist x.1 ↑(radialDirection x.1) ≤ _
 have y : (‖x.1‖-1) • (radialDirection x.1).val = x.1-(radialDirection x.1).val := by
    rw [sub_smul, one_smul, scale_radialDirection]
 rw[dist_eq_norm_sub,←y, norm_smul, t, mul_one, Real.norm_eq_abs]
 grind

variable {x y : Tower} {U : Set complexTwoSpace}

lemma normalize_boundary
    (s : SameBoundaryGerm x.attachingBoundary.chart id)
    (a : x.Admissible) (t : x.HasLevels Tower.cappingPattern)
    (o : IsOpen U) (e : InwardBoundary x.attachingBoundary U) (h : x.interiorSupport ⊆ U) :
    ∃ (r d : ℝ) (f : RadialChange r d) (Y : Tower), Y.Admissible ∧ Y.HasLevels Tower.cappingPattern ∧
       AgreesOnCollar identityChart Y.attachingBoundary.chart ∧ AdmissibleNeighborhood Y (f.radialHomeomorph '' U) := by
 have i:∀ᶠz in 𝓝ˢ attachingCircle,(z∈U ↔ ‖z.1‖<1) ∧ (z∈x.support→ ‖z.1‖≤1 ∧ z.2=0):=by
    apply eventually_nhdsSet_iff_forall.mpr
    intro z m
    filter_upwards[s.compactOpenNhds m, e z m, a.boundaryModel z m] with y f t b
    change x.attachingBoundary.chart y = y at f
    rw[f] at t b
    exact ⟨t, fun v => ⟨mem_closedUnitDisk_iff.mp <| x.boundaryDomain_sub (b.mp v).1, (b.mp v).2⟩⟩
 obtain ⟨d, j, u⟩ := exists_thickening i
 have n :¬x.IsTerminal := by cases x <;> simp_all only [Tower.IsTerminal, Tower.cappingPattern,
      List.cons_ne_nil, Tower.not_depth_nil_attach, Tower.depth_leaf_iff, not_false_eq_true]
 obtain ⟨r, ⟨y, b, c, m⟩, l, q⟩ := ((a.trim n s).and (Ioo_mem_nhdsLT
      (show max (1-d) 0 < 1 by simp [j]))).exists
 obtain ⟨f⟩ := exists_rescaling c.pos q j

 have k : closedAnnularBlock r (1+d) d ⊆ closedAnnularBlock (1-d) (1+d) d := by
    intro z w; rw [closedAnnularBlock_iff] at w⊢; grind
 have r' : Disjoint y.interiorSupport (closedAnnularBlock r (1+d) d) := by
    refine disjoint_left.mpr fun z w v => disjoint_left.mp c.disjoint w ?_
    have p := (u z (k v)).2
       (show z ∈ x.support from c.union_eq ▸ (Or.inl w.1))
    exact mem_image_of_mem id (show z ∈ zeroSlice (Handles.closedUnitAnnulus r) from
        ⟨⟨(closedAnnularBlock_iff.mp v).1, p.1⟩, p.2⟩)
 have v : y.support ⊆ U := by
    rw[y.support_eq_union]
    apply union_subset _ ?_
    · rintro z w; apply h
      refine ⟨c.union_eq ▸ (Or.inl w.1), ?_⟩
      rw[FramedCircle.support, s.image_attachingCircle_eq, image_id]
      intro i
      have t := attachingCircle_iff.mp i
      exact disjoint_left.mp c.disjoint w (mem_image_of_mem id <|
        show z ∈ zeroSlice (Handles.closedUnitAnnulus r) from ⟨⟨t.1 ▸ c.le_one, t.1.le⟩, t.2⟩)
    rw[FramedCircle.support, c.finalBoundary.image_attachingCircle_eq]
    rintro _ ⟨z, w, rfl⟩
    have p :‖(radialScaling r z).1‖= r := by
      rw[radialScaling_eq, norm_smul_of_nonneg c.pos.le, (attachingCircle_iff.mp w).1, mul_one]
    have g : radialScaling r z ∈ closedAnnularBlock r (1+d) d := by rw [closedAnnularBlock_iff, p]; simp [radialScaling_eq, (attachingCircle_iff.mp w).2]; grind
    exact (u _ (k g)).1.mpr (p.trans_lt q)

 refine ⟨_, _, f, _, b.admissible_image f.ambientEquiv, Tower.hasLevels_map (m _ t) _,?_, ⟨f.radialHomeomorph.isOpenMap _ o,?_,?_,?_⟩⟩
 · rw[y.map_attachingBoundary]
   exact f.agreesOnCollar.transfer (EventuallyEq.fun_comp c.finalBoundary f.radialHomeomorph)
 · intro z h
   obtain ⟨p, rfl⟩ := f.radialHomeomorph.surjective z
   rw[f.radialHomeomorph.injective.mem_set_image, f.radial_bound_iff]
   exact (u p (k (f.mem_region_iff.mp h))).1
 · rw[y.map_W]; exact image_mono v
 rw[y.map_interiorSupport]
 exact disjoint_left.mpr (by
    rintro _ ⟨z, w, rfl⟩ p
    exact disjoint_left.mp r' w (f.mem_region_iff.mp (protected_subset p)))

lemma exists_filling_of_normalization
    (s : SameBoundaryGerm x.attachingBoundary.chart id)
    (a : x.Admissible) (t : x.HasLevels Tower.cappingPattern)
    (o : IsOpen U) (e : InwardBoundary x.attachingBoundary U) (h : x.interiorSupport ⊆ U) :
    ∃u:complexTwoSpace ≃ₜ complexTwoSpace,SameBoundaryGerm u id ∧ MapsTo (diskMap u) (ball 0 1) U:=by
 obtain ⟨_, _, f, y, b, c, m, w⟩ := normalize_boundary s a t o e h
 obtain ⟨u, _, l, r⟩ := transfer_from_compactification b c m w
 refine ⟨(f.radialHomeomorph.trans u).trans f.radialHomeomorph.symm,
   eventually_nhdsSet_iff_forall.mpr (fun z w =>?_),
   fun z w =>?_⟩
 · have p := attachingCircle_iff.mp w
   filter_upwards[f.radialHomeomorph.continuous.continuousAt.eventually
      (r _ (f.norm_fst.trans ((congrArg _ p.1).trans f.at_one)) (f.snd_eq_zero p.2))]
    with x q
   simp only [Homeomorph.trans_apply, q, id_eq, Homeomorph.symm_apply_apply]

 rw[diskMap, Homeomorph.trans_apply, Homeomorph.trans_apply]
 change u _ ∈ f.radialHomeomorph.symm ⁻¹' _
 rw [←Homeomorph.image_eq_preimage_symm]
 have v := f.radial_bound_iff (z := (z, 0))
 rw[show f.radialHomeomorph (z, 0) = ((f.radialHomeomorph (z, 0)).1, 0) from Prod.ext rfl (f.snd_eq_zero rfl)]
 exact l (mem_ball_zero_iff.mpr (v.mpr (mem_ball_zero_iff.mp w)))

end DifferentialTopology.Handles.CommonExterior

end

end

end OAI
