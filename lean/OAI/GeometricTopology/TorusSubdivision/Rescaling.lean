module

public import OAI.GeometricTopology.TorusSubdivision.Refinement

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section

variable {ι : Type} [Finite ι] {C : DisjointTori ι} {p : HeightInterval} {i j : ι}

namespace PlugTemplate
abbrev plugImage (h : PlugTemplate C i) : Set BandSpace := h.chart '' h.shape

variable (f : PlugTemplate C i)
omit [Finite ι] in
lemma compact : IsCompact f.plugImage := f.profile.compact.image f.embedding.continuous
lemma core_notempty (c : TorusChart) : c.solidImage.Nonempty := solid_con.1.image _
lemma core_non (c : TorusChart) (p : HeightInterval) :
    (c.solidImage ×ˢ p.closedInterval).Nontrivial := by
  obtain ⟨x, h⟩ := core_notempty c; exact ⟨(x, p.a), ⟨h, p.low⟩, (x, p.z), ⟨h, p.high⟩,
    fun e => p.lt_end.ne (congrArg Prod.snd e)⟩

omit [Finite ι] in
lemma shrinkable_plugImage {U : BandSpace → CompactifiedSpace} (k : IsOpenEmbedding U) :
    Shrinkable (U '' f.plugImage) := by
  unfold plugImage; rw [← image_comp]
  have m := k.toIsEmbedding.comp f.embedding
  refine (Collapsible.local_of m f.profile.compact ?_ f.profile.avoids_rim ?_ (f.profile.collapsible f.radius_pos f.radius_lt_one)).shrinkable
  · exact ⟨center, f.profile.contains_centralDisk _ (by simpa [center] using f.radius_pos.le) rfl⟩
  rw [image_comp]; exact k.isOpenMap _ f.open_all

end PlugTemplate

lemma maps_frontier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {S : Set X} {x : X} (h : x ∈ frontier S) (p : IsEmbedding f) : f x ∈ frontier (f '' S) := by
  apply p.continuous.frontier_preimage_subset _
  rwa [preimage_image_eq S p.injective]

lemma changeHeight_apply (b : ℝ ≃ₜ ℝ) (x: OpenSolidTorus) (s:ℝ) :
    ((Homeomorph.refl OpenSolidTorus).prodCongr b : BandSpace≃ₜ _) (x,s)=(x,b s) := rfl

def changeHeight (e : ℝ≃ₜℝ) : BandSpace≃ₜ BandSpace := (Homeomorph.refl _).prodCongr e

lemma transport_img (v : ℝ ≃ₜ ℝ) (B : Set OpenSolidTorus) (z : Set ℝ) :
    B ×ˢ (v '' z) = changeHeight v '' (B ×ˢ z) := by
  ext ⟨x, y⟩; change (_ ∧ _) ↔ _; constructor
  · rintro ⟨h, a, t, (u : v a = y)⟩; subst y; exact ⟨(x, a), ⟨h, t⟩, rfl⟩
  rintro ⟨⟨x', y'⟩, ⟨h, t⟩, k⟩; obtain ⟨rfl, v⟩ := Prod.mk.inj (show (x', v y') = (x, y) from k)
  exact ⟨h, y', t, v⟩

lemma height_image (v : ℝ ≃ₜ ℝ) (B : Set BandSpace) : Prod.snd '' (changeHeight v '' B) = v ''
    (Prod.snd '' B) := by
  rw [image_image, image_image]; rfl

/-- Transport a plug template into a specified BAND; individually. -/
structure PlugPlacement (p : HeightInterval) {C : DisjointTori ι} {i : ι} (f : PlugTemplate C i) where
  t : HeightInterval.Subinterval p
  η : ℝ ≃ₜ ℝ
  image_interval : t.q.closedInterval = η '' f.interval.closedInterval

namespace PlugPlacement
variable {f : PlugTemplate C i} (v : PlugPlacement p f)
abbrev half := (C.charts i).solidImage ×ˢ v.t.q.closedInterval
abbrev plugImage := changeHeight v.η '' f.plugImage

omit [Finite ι] in
lemma subset_plugImage : v.half ⊆ v.plugImage := by
  unfold half plugImage; rw [v.image_interval, transport_img]; exact image_mono f.contains_torus

omit [Finite ι] in
lemma compact : IsCompact v.plugImage := f.compact.image (changeHeight _).continuous

omit [Finite ι] in
lemma case_of (a) (h : a ∈ v.plugImage) : a.1 ∈ interior solid := by
  obtain ⟨t, u, rfl⟩ := h; exact (f.inside_solid u).1

omit [Finite ι] in
/-- carry the witness that this gap value can be approached from OFF all the gaps -/
lemma exists_boundary_point : ∃ x ∈ v.half, x ∈
    (C.charts i).boundaryImage ×ˢ v.t.q.openInterval ∧ x ∈ frontier v.plugImage := by
  obtain ⟨x, ⟨t, v'⟩, a⟩ := f.boundary_control
  have V : v.η x.2 ∈ v.t.q.openInterval := by rw [← HeightInterval.interior_interval, v.image_interval, ← Homeomorph.image_interior, HeightInterval.interior_interval]; exact mem_image_of_mem _ v'
  exact ⟨changeHeight v.η x, ⟨(C.charts i).boundary_subset t, Ioo_subset_Icc_self V⟩, ⟨t, V⟩, maps_frontier a (changeHeight _).isEmbedding⟩

omit [Finite ι] in
lemma finite_exceptional_heights (j : ι) : (Prod.snd '' (((C.charts j).solidImage ×ˢ (univ : Set ℝ)) ∩
    (v.plugImage \ v.half))).Finite := by
  convert! ((f.height_control j).image v.η) using 1; unfold half plugImage
  rw [v.image_interval, transport_img, ← image_sdiff (changeHeight _).injective,
    ← height_image, image_inter (changeHeight _).injective, ← transport_img, image_univ, v.η.surjective.range_eq]

-- Lean area helpers
omit [Finite ι] in
lemma shrinkable_image (c : TorusChart) : Shrinkable (c.map '' v.plugImage) := by
  rw [show c.map '' _ = (c.map ∘ changeHeight v.η) '' f.plugImage from (image_comp ..).symm]; exact
    f.shrinkable_plugImage (c.isOpenEmbedding_map.comp (changeHeight v.η).isOpenEmbedding)
end PlugPlacement

end
end GeometricTopology.TorusSubdivision

end

end OAI
