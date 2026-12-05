module

public import OAI.GeometricTopology.TorusEmbedding.Assembly

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusCompression
open Function Set Filter Topology TopologicalSpace Metric TorusEmbedding TorusSubdivision _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain
open scoped InvarianceOfDomain.Point TorusSubdivision
set_option autoImplicit false
noncomputable section

variable {ι : Type} {κ : ι → Type} [Finite ι] [∀ i, Finite (κ i)]
variable (p : DisjointTori ι) (q : ∀ i, DisjointTori (κ i))

abbrev productInclusion (p : TorusChart) (x : BandSpace) : BandSpace := (p.e x.1, x.2)
lemma isOpenEmbedding_inclusion (p : TorusChart) : IsOpenEmbedding (productInclusion p) :=
    p.embeds.prodMap IsOpenEmbedding.id
lemma image_prod {S T} (p : TorusChart) : productInclusion p '' (S ×ˢ T) = (p.e '' S) ×ˢ T := by
 change Prod.map p.e id '' (_ ×ˢ _) = _; rw [prodMap_image_prod, image_id]

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma solidImage_comp (i : ι) (j : κ i) :
    (TorusChart.compose (p.charts i) ((q i).charts j)).solidImage = (p.charts i).e ''
    ((q i).charts j).solidImage := image_comp (p.charts i).e ((q i).charts j).e solid

protected def composeTori : DisjointTori (Σ i, κ i) where
 charts i := (p.charts i.1).compose ((q i.1).charts i.2)
 inside i := (subset_of_eq (solidImage_comp p q i.1 i.2)).trans ((image_mono ((q i.1).inside i.2 |>.trans interior_subset)).trans (p.inside i.1))
 disjoint i j h := by
   rcases i with ⟨i, v⟩; rcases j with ⟨j, w⟩
   change Disjoint (TorusChart.solidImage _) (TorusChart.solidImage _)
   rw [solidImage_comp p q i v, solidImage_comp p q j w]; by_cases k : i = j
   · subst j; exact disjoint_image_of_injective (p.charts i).embeds.injective ((q i).disjoint (fun p => h (p ▸ rfl)))
   exact (p.disjoint k).mono (image_mono ((q i).inside v |>.trans interior_subset)) (image_mono ((q j).inside w |>.trans interior_subset))

namespace Series
omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma image_solidTorus (i : ι) (j : κ i) :
    ((TorusCompression.composeTori p q).charts ⟨i, j⟩).solidImage = (p.charts i).e ''
    ((q i).charts j).solidImage := solidImage_comp p q i j

abbrev childRegion (i : ι) := (p.charts i).e '' (q i).drilledTorus
omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma childRegion_subset (i : ι) : childRegion p q i ⊆ (p.charts i).solidImage :=
    image_mono (q i).floor_sub
omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma pairwise_disjoint : Pairwise (Disjoint on childRegion p q) := fun i j h => (p.disjoint h).mono (childRegion_subset p q i) (childRegion_subset p q j)
omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma inter_eq_boundary (i) : p.drilledTorus ∩ childRegion p q i = (p.charts i).boundaryImage := by
 refine subset_antisymm ((inter_subset_inter_right _ (childRegion_subset p q i)).trans (subset_of_eq (p.inter_drilled i)))
   (subset_inter (p.boundary_subset_drilled _) (image_mono (q i).boundaryTorus_floor)) -- `right` conventions test

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma drilledTorus_comp : (TorusCompression.composeTori p q).drilledTorus = p.drilledTorus ∪ ⋃ i, childRegion p q i := by
 ext x; constructor
 · intro h; by_cases H : x ∈ p.drilledTorus; exact Or.inl H
   have i := (TorusCompression.composeTori p q).floor_sub h
   obtain ⟨t, t'⟩ := mem_iUnion.mp (show x ∈ ⋃ i, interior (p.charts i).solidImage from Classical.byContradiction (fun t => H ⟨i, t⟩))
   obtain ⟨m, d, rfl⟩ := interior_subset t'
   refine Or.inr (mem_iUnion.mpr ⟨t, mem_image_of_mem _ (show m ∈ _ from ?_)⟩)
   refine ⟨d, fun u => ?_⟩
   obtain ⟨j, v⟩ := mem_iUnion.mp u; apply h.2; refine mem_iUnion.mpr ⟨⟨t, j⟩,?_⟩
   rw [image_solidTorus p q t j, inside_map _ (p.charts t).embeds]; exact mem_image_of_mem _ v
 rintro (v|v)
 · refine ⟨p.floor_sub v, fun k =>?_⟩; obtain ⟨⟨i, j⟩, K⟩ := mem_iUnion.mp k
   apply v.2; refine mem_iUnion.mpr ⟨i, interior_mono (s := (TorusCompression.composeTori p q).charts ⟨i, j⟩|>.solidImage) ?_ K⟩
   rw [image_solidTorus p q i j]; exact image_mono ((q i).inside j|>.trans interior_subset)
 obtain ⟨i, v⟩ := mem_iUnion.mp v; obtain ⟨y, h, rfl⟩ := v
 have k : (p.charts i).e y ∈ _ := mem_image_of_mem _ (show y ∈ solid from (q i).floor_sub h)
 refine ⟨interior_subset (p.inside i k), fun b => ?_⟩; obtain ⟨⟨x, j⟩, p0⟩ := mem_iUnion.mp b
 change _ ∈ interior (TorusChart.solidImage _) at p0; rw [image_solidTorus p q x j, inside_map _ (p.charts x).embeds] at p0
 by_cases i': i = x
 · subst x; exact h.2 (mem_iUnion.mpr ⟨j, (p.charts i).embeds.injective.mem_set_image.mp p0⟩)
 exact disjoint_left.mp (p.disjoint i') k (image_mono ((interior_subset.trans ((q x).inside j)).trans interior_subset) p0)

omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma exists_plugTemplate (i : ι) (j : κ i) (h : Nonempty (PlugTemplate (q i) j)) : Nonempty
    (PlugTemplate (TorusCompression.composeTori p q) ⟨i, j⟩) := by
 obtain ⟨k⟩ := h
 let S := TorusCompression.composeTori p q; let e := productInclusion (p.charts i); have s := isOpenEmbedding_inclusion (p.charts i)
 let y := e ∘ k.chart
 have B : y '' k.shape = e '' (k.chart '' k.shape) := image_comp ..
 have L : e '' (((q i).charts j).solidImage ×ˢ k.interval.closedInterval) = (S.charts ⟨i, j⟩).solidImage ×ˢ k.interval.closedInterval := by
   change productInclusion _ ''_ = _; rw [image_prod]; rw [← solidImage_comp p q i j]; rfl
 have c : y '' k.shape ⊆ (p.charts i).solidImage ×ˢ univ := by
   rw [B]; exact (image_mono (k.inside_solid.trans (Set.prod_mono interior_subset Subset.rfl))).trans (subset_of_eq (image_prod (p.charts i)))
 refine ⟨{interval := k.interval
          shape := k.shape
          radius := k.radius
          radius_pos := k.radius_pos
          radius_lt_one := k.radius_lt_one
          profile := k.profile
          chart := y
          embedding := s.toIsEmbedding.comp k.embedding
          open_all := by rw [show y '' _ = _ from image_comp ..]; exact s.isOpenMap _ k.open_all
          contains_torus := L ▸ (B.symm ▸ image_mono k.contains_torus)
          inside_solid := c.trans (Set.prod_mono (p.inside _) Subset.rfl)
          boundary_control :=?_
          height_control :=?_}⟩
 · obtain ⟨x, d, f⟩ := k.boundary_control
   refine ⟨e x,?_,?_⟩
   · refine ⟨?_, d.2⟩; change _ ∈ TorusChart.boundaryImage ((p.charts i).compose _); dsimp only [TorusChart.compose, TorusChart.boundaryImage]; rw [image_comp]; exact mem_image_of_mem _ d.1
   have R := k.profile.compact.image k.embedding.continuous
   rw [B, frontier, (R.image s.continuous).isClosed.closure_eq, inside_map _ s]; exact ⟨mem_image_of_mem _ ( R.isClosed.frontier_subset f ),
     fun t => f.2 (s.injective.mem_set_image.mp t)⟩
 · rintro ⟨a, b⟩
   by_cases h : a = i
   · subst a; refine (k.height_control b).subset ?_
     rintro _ ⟨x, ⟨w, d⟩, rfl⟩; obtain ⟨t, u, rfl⟩ := B ▸ d.1
     refine ⟨t, ⟨⟨?_, mem_univ _⟩, u, fun p => d.2 (L ▸ mem_image_of_mem _ p)⟩, rfl⟩
     apply (p.charts i).embeds.injective.mem_set_image.mp; exact (solidImage_comp p q i b) ▸ w.1
   refine finite_empty.subset ?_
   rintro _ ⟨x, ⟨w, v⟩, rfl⟩; exact disjoint_left.mp (p.disjoint h)
    (image_mono ((q a).inside b|>.trans interior_subset) ((solidImage_comp p q a b) ▸ w.1)) (c v.1).1 |>.elim
end Series
end
end GeometricTopology.TorusCompression

end

end OAI
