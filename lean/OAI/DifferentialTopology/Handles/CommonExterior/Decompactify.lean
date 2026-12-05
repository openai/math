module

public import OAI.DifferentialTopology.MovingPoints
public import OAI.GeometricTopology.TorusEmbedding.AngularCoordinates

/-! Moving the point at infinity by a homeomorphism fixed on a prescribed region. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.CommonExterior
open GeometricTopology.InvarianceOfDomain Point GeometricTopology.TorusSubdivision GeometricTopology.TorusSubdivision.InitialBand
open GeometricTopology.TorusEmbedding (TorusParametrization compactify isOpenEmbedding_compactify squareCoordinates ComplexPlanePair)
open scoped GeometricTopology.TorusSubdivision GeometricTopology.InvarianceOfDomain.Point OnePoint

lemma preconnected_radial {D : Set ℝ} (d : IsPreconnected D) :
 IsPreconnected {x : ℂ|‖x‖ ∈ D} := by
 have q : {x : ℂ|‖x‖ ∈ D} = (fun p : ℝ × ℂ => p.1 • p.2) ''
   ((D ∩ Ici 0) ×ˢ sphere 0 1) := by
    refine Subset.antisymm ?_ ?_
    · intro x h
      by_cases e : x = 0
      · exact ⟨(‖x‖, 1), ⟨⟨h, norm_nonneg _⟩, by simp⟩, by simp[e]⟩
      exact ⟨(‖x‖,‖x‖⁻¹ • x), ⟨⟨h, norm_nonneg _⟩, by
        simp[e]⟩,
        smul_inv_smul₀ (by positivity) _⟩
    rintro _ ⟨⟨u, v⟩, ⟨h, j⟩, rfl⟩
    rw [mem_ofPred_eq, norm_smul_of_nonneg h.2, mem_sphere_zero_iff_norm.mp j, mul_one]
    exact h.1
 rw[q]
 have : OrdConnected (D ∩ Ici 0) := d.ordConnected.inter inferInstance
 exact (this.isPreconnected.prod (isPreconnected_sphere (by simp) 0 1)).image _
     continuous_smul.continuousOn

def excludedSet := (Rect.closed (3/2) (1/2) ∪ ProtectedRegion.protectedSubset)ᶜ
lemma isOpen_exterior : IsOpen excludedSet :=
    ((Rect.compact _ _).union (isCompact_strip ..)).isClosed.isOpen_compl

lemma preconnected_preimage : IsPreconnected (compactify ⁻¹' excludedSet) := by
 let W (r : ℝ) := {x : ℂ | ‖x‖>r}
 have v (r) : IsPreconnected (W r) := preconnected_radial isPreconnected_Ioi
 have q : compactify ⁻¹' excludedSet =
      (W (5/2) ×ˢ univ ∪ univ ×ˢ W GeometricTopology.TorusSubdivision.innerRadius) ∪ ball 0 (5/4) ×ˢ W (1/2) := by
   ext ⟨x, y⟩
   simp only [excludedSet, mem_preimage, mem_compl_iff, mem_union, compactify, Rect.mem_closed, ProtectedRegion.protectedSubset, mem_strip,
      show (⇑GeometricTopology.TorusEmbedding.squareCoordinates) = Prod.map ⇑GeometricTopology.TorusEmbedding.squareHomeomorph ⇑GeometricTopology.TorusEmbedding.squareHomeomorph from rfl, Prod.map_fst, Prod.map_snd,
      GeometricTopology.TorusEmbedding.norm_meter, mem_prod, mem_univ, true_and, and_true, W, mem_ofPred_eq,
      mem_ball_zero_iff]
   unfold GeometricTopology.TorusSubdivision.innerRadius
   push Not
   grind -verbose [show (5 : ℝ)/4 ≤ 3/2 by norm_num]
 rw[q]

 have h :‖(3 : ℂ)‖= 3 := by norm_num
 have a : 3 ∈ W GeometricTopology.TorusSubdivision.innerRadius := show ‖(3 : ℂ)‖>GeometricTopology.TorusSubdivision.innerRadius by rw[h]; norm_num[GeometricTopology.TorusSubdivision.innerRadius]
 have b : 3 ∈ W (5/2) := show ‖(3 : ℂ)‖>5/2 by rw[h]; norm_num
 have c : 3 ∈ W (1/2) := show ‖(3 : ℂ)‖>1/2 by rw[h]; norm_num
 exact .union (0, 3) (Or.inr ⟨trivial, a⟩) ⟨mem_ball_self (by norm_num), c⟩
    (.union (3, 3) ⟨b, trivial⟩ ⟨trivial, a⟩
      ((v _).prod isPreconnected_univ) (isPreconnected_univ.prod (v _)))
    (Metric.isPreconnected_ball.prod (v _))

lemma join_excludedSet : IsPreconnected excludedSet := by
 have d : DenseRange compactify := OnePoint.denseRange_coe.comp
    squareCoordinates.surjective.denseRange OnePoint.continuous_coe
 have k := preconnected_preimage.image _ isOpenEmbedding_compactify.continuous.continuousOn
 rw [image_preimage_eq_inter_range] at k
 exact k.subset_closure inter_subset_left
    ((subset_inter Subset.rfl (fun _ _ => d _)).trans isOpen_exterior.inter_closure)

lemma far_excludedSet : (∞: CompactifiedSpace) ∈ excludedSet := by
 rintro (h|h) <;> exact far_free h

lemma move_infinity (x:CompactifiedSpace) (n:x∈excludedSet):
    ∃f:CompactifiedSpace≃ₜCompactifiedSpace,f ∞=x∧
 EqOn ⇑f id excludedSetᶜ := by

 have r : excludedSet ⊆ range ((inversionHomeomorph PlaneProduct) ∘ point) := by
    intro y h
    have d : y ≠ point 0 := by rintro rfl; apply h; left; norm_num[Rect.mem_closed]
    have n : inversionHomeomorph PlaneProduct y ≠∞ := fun g => d ((earth_earth _).symm.trans
       ((congr_arg _ g).trans (earth_far ..)))
    obtain ⟨z, e⟩ := OnePoint.ne_infty_iff_exists.mp n
    exact ⟨_, (congr_arg _ e).trans (earth_earth _)⟩

 let g := inversionHomeomorph PlaneProduct ∘ point
 have i : IsOpenEmbedding g := (inversionHomeomorph _).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
 have w := isOpen_exterior.preimage i.continuous
 have c : IsPreconnected (g ⁻¹' excludedSet) :=
   i.toIsEmbedding.toIsInducing.isPreconnected_image.mp (by
     rw[image_preimage_eq_of_subset r]; exact join_excludedSet)

 obtain ⟨y, y'⟩ := r n
 obtain ⟨d, l, h⟩ := isAmbientIsotopyEnd_point c (w.mem_nhdsSet.mpr Subset.rfl)
   (show 0 ∈ g ⁻¹' excludedSet from show inversionHomeomorph PlaneProduct (point 0) ∈ excludedSet from far_earth (E := PlaneProduct) ▸ far_excludedSet)
   (show y ∈ g ⁻¹' excludedSet from show (inversionHomeomorph PlaneProduct ∘ point) y ∈ excludedSet from y' ▸ n)
 let f := (inversionHomeomorph PlaneProduct).trans (d.onePointCongr.trans (inversionHomeomorph PlaneProduct))

 have s (z) : f (g z) = g (d z) := by
    unfold f g
    simp only[comp_apply, Homeomorph.trans_apply, earth_earth]
    rfl
 refine ⟨f,?_,?_⟩
 · rw [←show g 0 =∞ from far_earth, s, h]; exact y'
 intro z m
 by_cases d': inversionHomeomorph PlaneProduct z =∞
 · change inversionHomeomorph _ (d.onePointCongr (inversionHomeomorph PlaneProduct z)) = z
   exact (congr_arg _ (show d.onePointCongr _ = inversionHomeomorph PlaneProduct z from by rw[d']; rfl)).trans (earth_earth z)

 obtain ⟨p, j⟩ := OnePoint.ne_infty_iff_exists.mp d'
 have e : g p = z := (congr_arg _ j).trans (earth_earth _)
 rw [←e, s, l.fixed_outside p (show p ∉ g ⁻¹' excludedSet from show g p ∉ excludedSet from e ▸ m)]
 rfl

lemma mem_range_iff {z : CompactifiedSpace} : z ∈ range compactify ↔ z ≠∞ :=
 ⟨by rintro ⟨_, rfl⟩; exact OnePoint.coe_ne_infty _,
  fun m => let ⟨x, d⟩ := OnePoint.ne_infty_iff_exists.mp m
         ⟨squareCoordinates.symm x, (congr_arg point (squareCoordinates.apply_symm_apply x)).trans d⟩⟩

lemma exists_chart_fixing_reserved_set
    {f : AttachingRegion → Prop} {H : AttachingRegion} {U : Set ComplexPlanePair}
    (a : ProtectedRegion H (compactify '' U)) (c : f H) (q : Refinable f) :
    ∃e:ComplexPlanePair ≃ₜ ComplexPlanePair, EqOn e id (compactify ⁻¹' ProtectedRegion.protectedSubset) ∧
       MapsTo e (compactify ⁻¹' Rect.closed (3/2) (1/2)) U := by
 obtain ⟨g, i, v⟩ := a.exists_relative_homeomorph c q
 have w : g.symm ∞ ∈ excludedSet := by
    rintro (h|h)
    · have := v h
      rw[g.apply_symm_apply] at this
      exact mem_range_iff.mp (image_subset_range _ _ this) rfl
    rw [show g.symm ∞=∞ from (i h).symm.trans (g.apply_symm_apply _)] at h
    exact far_free h

 obtain ⟨d, u, F⟩ := move_infinity _ w
 let j := d.trans g
 have n : j ∞=∞ := by simp [j, u]
 have E : j '' range compactify = range compactify := by
   simp only [show range compactify = {∞}ᶜ from Set.ext fun _ => mem_range_iff, Homeomorph.image_compl, image_singleton, n]

 let t := isOpenEmbedding_compactify.toIsEmbedding.toHomeomorph
 let e := t.trans (((j.image (range compactify)).trans (Homeomorph.setCongr E)).trans t.symm)
 have s (x) : compactify (e x) = j (compactify x) := congr_arg Subtype.val (t.apply_symm_apply _)

 refine ⟨e, fun x k => isOpenEmbedding_compactify.injective ((s _).trans
    ((congr_arg g (F (show compactify x ∈ excludedSetᶜ by rw[excludedSet, compl_compl]; exact Or.inr k))).trans (i k))), fun x k =>?_⟩
 have z := v k
 apply (isOpenEmbedding_compactify.injective.mem_set_image (s := U)).mp
 rw[s, show ∀ x, j x = g (d x) from fun _ => rfl, F
    (show compactify x ∈ excludedSetᶜ by rw [excludedSet, compl_compl]; exact Or.inl k)]
 exact z

end DifferentialTopology.Handles.CommonExterior

end

end

end OAI
