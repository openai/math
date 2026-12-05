module

public import OAI.GeometricTopology.TorusCompression.Cutting

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusCompression
open Function Set Filter Topology TopologicalSpace Metric TorusEmbedding TorusSubdivision _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain Cut
open scoped InvarianceOfDomain.Point TorusSubdivision
set_option autoImplicit false
noncomputable section
variable {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)] {q : TorusParametrization} {a : Cut q ι} {C : DisjointTori ι}
 {b : ChildCuts (κ := κ) a} (w : CompatibleCuts a b) {D : ∀ i, DisjointTori (κ i)} {T : HeightInterval} {r : RadiusProfile T}
 (p : Realization C r a) (B : ∀ i, Realization (D i) r (b i))
include w
omit [∀ (i : ι), Finite (κ i)] in
lemma realize_composition : ∃ h : Realization (TorusCompression.composeTori C D) r
    (w.composeCuts a b), h.patch = p.patch ∪ ⋃ i, (B i).patch := by
 let L i := Series.childRegion C D i ×ˢ T.closedInterval
 let R (i : ι) := (CompactGraph.ofInjection ((D i).floor_compact.prod (isCompact_Icc)) (productInclusion (C.charts i))
   (isOpenEmbedding_inclusion _).continuous.continuousOn (image_prod _) (isOpenEmbedding_inclusion _).injective.injOn : CompactGraph _ (L i)).symm.trans (B i).identification
 have f i x y (h : (B i).identification.rel x y) : (R i).rel (productInclusion (C.charts i) x) y := ⟨x, ⟨x, (B i).identification.mem_source h, rfl, rfl⟩, h⟩
 have t : ∀ i j, (R i).Agrees (R j) := fun i j x y x' y' m n => by
   by_cases h : i = j; subst j; exact (R i).injective_iff m n
   refine iff_of_false (fun k => ?_) (fun k => ?_)
   · subst x'; exact disjoint_left.mp (Series.pairwise_disjoint C D h) ((R i).mem_source m).1 ((R j).mem_source n).1
   subst y'; exact disjoint_left.mp (w.top h) ((B i).patch_subset ((R i).mem_target m)) ((B j).patch_subset ((R j).mem_target n))
 let v := CompactGraph.glueFamily finite_univ R (fun i _ j _ => t i j)
 have V1 : p.identification.Agrees v := by
   rintro x y z w0 m ⟨i,-, n⟩
   constructor
   · rintro rfl
     obtain ⟨⟨a, b⟩, h, e⟩ := (show x.1 ∈ (C.charts i).boundaryImage from (Series.inter_eq_boundary C D i) ▸ (show _ ∈ _ ∩ _ from ⟨(p.identification.mem_source m).1, ((R i).mem_source n).1⟩))
     let a0 := boundaryEquivSphere.symm ⟨a, (show ((a, b) : OpenSolidTorus) ∈ TorusSubdivision.boundaryTorus from h).1⟩; let s := x.2
     have c : x = ((C.charts i).e (circlePoint a0, b), s) := Prod.ext e.symm rfl
     exact (p.identification.unique_right m (c.symm ▸ p.plug i a0 b s (p.identification.mem_source m).2)).trans ((R i).unique_right (c.symm ▸ f i _ _ ((B i).attach a0 b s (p.identification.mem_source m).2)) n)
   rintro rfl; obtain ⟨a, b0, s, h, rfl⟩ := p.footUpper i ⟨p.identification.mem_target m, w.fits i
     ⟨p.patch_subset (p.identification.mem_target m), (B i).patch_subset ((R i).mem_target n)⟩⟩; exact
      (p.identification.unique_left m (p.plug i a b0 s h)).trans ((R i).unique_left (f i _ _ ((B i).attach a b0 s h)) n)
 let q' := p.identification.glueUnion v V1
 have H : (C.drilledTorus ×ˢ T.closedInterval ∪ ⋃ i,⋃ _ : i ∈ (univ : Set ι), L i) =
     (TorusCompression.composeTori C D).drilledTorus ×ˢ T.closedInterval := by rw [Series.drilledTorus_comp]; simp [union_prod, L]; congr! 1; ext x; simp
 have Y : p.patch ∪ (⋃ i,⋃ _ : i ∈ (univ : Set ι), (B i).patch) = p.patch ∪ ⋃ i, (B i).patch := by simp
 refine ⟨{
   patch := _
   patch_subset := union_subset_union p.patch_subset (iUnion_mono (fun i => (B i).patch_subset))
   identification := q'.cast H Y
   attach := fun x y r t => Or.inl (p.attach x y r t)
   plug := fun i x y s h => Or.inr ⟨i.1, mem_univ _, f i.1 _ _ ((B i.1).plug i.2 x y s h)⟩
   intersection_subset := ?_
   footUpper i :=?_ }, rfl⟩
 · intro x u; rcases u with ⟨k, v⟩; apply p.intersection_subset; refine ⟨k.elim id (fun e => ?_), v⟩
   obtain ⟨i, g⟩ := mem_iUnion.mp e; exact (disjoint_left.mp (w.disjoint_parent_attachment i) v ((B i).patch_subset g)).elim
 intro x u; rcases u with ⟨h, t⟩; apply (B i.1).footUpper i.2; refine ⟨?_, t⟩
 rcases h with h|h; · exact (disjoint_left.mp (w.disjoint_child_attachment i.1 i.2) (p.patch_subset h) t).elim
 obtain ⟨j, v⟩ := mem_iUnion.mp h; by_cases l : i.1 = j; exact l.symm ▸ v
 exact (disjoint_left.mp (w.top l) ((b i.1).final_le i.2 t) ((B j).patch_subset v)).elim

omit [∀ (i : ι), Finite (κ i)] in
lemma Cut.Realizable.append (u : a.Realizable C) (d : ∀ i, (b i).Realizable (D i)) :
    (w.composeCuts a b).Realizable (TorusCompression.composeTori C D) := by
 intro V v m; filter_upwards [u _ v (subset_union_left.trans m), eventually_all.mpr (show ∀ i, _ from
    fun i=> d i _ v ((subset_iUnion (fun i=>(b i).boundary) i).trans (subset_union_right.trans m)))] with x k W -- expected?
 intro T r c; obtain ⟨p, u⟩ := k T r c; choose b wm using fun i => W i T r c
 obtain ⟨h, v⟩ := realize_composition w p b; exact ⟨h, v.symm ▸ union_subset u (iUnion_subset wm)⟩

end
end GeometricTopology.TorusCompression

end

end OAI
