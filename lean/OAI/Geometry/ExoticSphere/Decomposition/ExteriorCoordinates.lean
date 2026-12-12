import OAI.Geometry.ExoticSphere.Decomposition.TrimmedExterior

/-!
The image of the trimmed exterior is described in vertical bundle coordinates and avoids the removed
vertex.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Compression
open Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open OAI.Geometry.ExoticSphere.Decomposition.Seams hiding latticeRegion
open Sum (inl inr)

/-! Ambient slide of the split at seam 3. -/

section
open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus Western.Filling

namespace ExteriorCoords

lemma reparam_bicollar {n : ℕ} {A : OpenManifold n} [CompactSpace A.X]
    {M : Manifold.Collars.OrientedManifold (n+1)}
    (zip : A.X × Band → M.X)
    (l : (A.atlas.prod bandAtlas).LocalDiffeo M.atlas zip) (j : Injective zip)
    {d : ℝ} (hd : 0 < d) (h : d < 1) :
    ∃ m : Manifold.Collars.OrientedEmbedding M M, Surjective m.f ∧
      (∀ y, y ∉ range zip → m.f y = y) ∧
      (∀ x (t : Band), t.val ≤ -d → m.f (zip (x, t)) = zip (x, t)) ∧
      (∀ x t, m.f (zip (x, Band.pos t)) = zip (x, Band.pos (CollarShift.shift t))) := by
  let η : Manifold.Collars.IncreasingDiffeo := ⟨_, CollarShift.smooth, CollarShift.deriv_pos, CollarShift.surjective⟩
  obtain ⟨p, u, v⟩ := Manifold.Collars.IncreasingDiffeo.refl.splice' η (neg_lt_zero.mpr hd)
    (show -d < CollarShift.η 0 from CollarShift.eta_zero.symm ▸ (neg_lt_zero.mpr hd).trans CollarShift.width_pos)
  have hi (x) (hx : 3/4 ≤ x) : p x = x :=
    (v x (by linarith)).trans (CollarShift.eta_eq_self hx)
  have a : p (-1) = -1 := u _ (neg_le_neg h.le)
  have b := hi 1 (by norm_num)

  have fit : ∀ t, MapsTo ((Manifold.Collars.EmbeddingIsotopy.blend p).f t)
      (range (Subtype.val : Band → ℝ)) (range (Subtype.val : Band → ℝ)) := by
    rw [Subtype.range_coe]
    exact fun t _ hx => Manifold.Collars.EmbeddingIsotopy.blend_mem p t (convex_Ioo ..) hx
      ((p.maps_Ioo a b _).mpr hx)
  obtain ⟨q, g⟩ := (Manifold.Collars.EmbeddingIsotopy.blend p).pull (B := openBand)
    Subtype.val Manifold.Orientation.positive_band_val.regular Subtype.val_injective fit
  let K := {z : Band | z.val ∈ Icc (-d) (3/4)}
  have c : IsCompact K := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show K = Subtype.val ⁻¹' Icc (-d) (3/4) from rfl,
      image_preimage_eq_of_subset]
    · exact isCompact_Icc
    rw [Subtype.range_coe]
    exact Icc_subset_Ioo (neg_lt_neg h) (by norm_num)
  obtain ⟨r, k, off⟩ := ((Manifold.Collars.EmbeddingIsotopy.refl A).prod q).push zip l j _
    (((isCompact_univ.prod c).image l.contMDiff.continuous).isClosed)
    (image_subset_range ..) (by
      rintro ⟨x, y⟩ n t
      refine Prod.ext rfl (Subtype.ext ((g t y).trans ?_))
      have f : p y.val = y.val := by
        rcases not_and_or.mp (show y ∉ K from fun b => n ⟨_,⟨trivial,b⟩,rfl⟩) with s | s
        · exact u _ (le_of_not_ge s)
        exact hi _ (le_of_not_ge s)
      exact Manifold.Collars.EmbeddingIsotopy.blend_mem p t (convex_singleton _) rfl f)
  have read (x) (s) : r.f 1 (zip (x, s)) = zip (x, p.band a b s) :=
    (k _ _).trans (congrArg zip (Prod.ext rfl
      (Subtype.ext ((g _ _).trans (Manifold.Collars.EmbeddingIsotopy.blend_one ..)))))
  have out (y) (n : y ∉ range zip) := off y (fun k => n ((image_subset_range ..) k)) 1
  refine ⟨r.place 1, ?_, out,
    fun x t ht => (read x t).trans (congrArg zip (Prod.ext rfl (Subtype.ext (u _ ht)))),
    fun x t => (read _ _).trans (congrArg zip (Prod.ext rfl (Subtype.ext (v _ t.prop.1))))⟩
  intro y
  by_cases n : y ∈ range zip
  · obtain ⟨⟨x, s⟩, rfl⟩ := n
    obtain ⟨s, rfl⟩ := (p.band a b).surjective s
    exact ⟨_, read x s⟩
  exact ⟨_, out y n⟩

abbrev separatorCut := WestDecomposition.split West.attachment

lemma removedVertex (x) : separatorCut.j x = ungappedVertex 3 x :=
  split_right ..

lemma removedVertex_cuff (x t) :
    ungappedVertex 3 ((vertex 3).body.collar.map (x, t)) =
      separatorCut.tube (boundaryEquiv.symm x, Band.pos t) := by
  rw [separatorCut.tube_pos, ← removedVertex]
  change _ = separatorCut.j ((vertex 3).body.collar.map (boundaryEquiv (boundaryEquiv.symm x), t))
  rw [Diffeomorph.apply_symm_apply]

lemma removedVertex_run {x} (h : x ∉ range (vertex 3).body.collar.map) :
    separatorCut.j x ∉ range separatorCut.tube := by
  rw [← separatorCut.range_tube_swap]
  intro e
  obtain ⟨⟨y, t⟩, g⟩ := (separatorCut.swap.mem_tube_left x).mp e
  exact h ⟨(boundaryEquiv y, t), g⟩

abbrev exteriorInteriorMap : exterior.toCollaredPiece.inside.X → heightSplitting.Y.X :=
  exteriorInSeparator ∘ WestDecomposition.cutBody.inner.f

lemma exteriorInteriorMap_inj : Injective exteriorInteriorMap :=
  exteriorInSeparatorEmb.injective.comp WestDecomposition.cutBody.inner.open_emb.injective

lemma exteriorInteriorMap_range : range exteriorInteriorMap = (range separatorCut.j)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ ⟨z, e⟩
    obtain ⟨t, h, -⟩ := (separatorCut.pushout.eq_iff ..).mp e.symm
    exact WestDecomposition.cutBody.inner_not_boundary x ⟨t, h⟩
  intro h
  obtain ⟨x, rfl⟩ := (separatorCut.pushout.onto y).resolve_right h
  rcases WestDecomposition.cutBody.inner_or_boundary x with ⟨x,rfl⟩|⟨t,rfl⟩
  · exact ⟨x, rfl⟩
  exact (h ⟨_, (separatorCut.pushout.commutes t).symm⟩).elim

def outsideCollar (d : Half) :=
  exteriorInSeparator '' (WestDecomposition.cutBody.collar.truncation d)ᶜ

lemma outsideCollar_exteriorInteriorMap (d) : outsideCollar d ⊆ range exteriorInteriorMap := by
  rintro _ ⟨x, h, rfl⟩
  rcases WestDecomposition.cutBody.inner_or_boundary x with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact ⟨x, rfl⟩
  exact (h (WestDecomposition.cutBody.collar.boundary_subset_truncation _ ⟨_, rfl⟩)).elim

lemma slide (d : Half) (hd : 0 < d) :
    ∃ m : Manifold.Collars.OrientedEmbedding heightSplitting.Y heightSplitting.Y,
      range (m.f ∘ exteriorInteriorMap) = range westComplement.inclusion.f ∧
      ∀ y ∈ outsideCollar d, m.f y = y := by
  let : CompactSpace freeBoundary.X := exterior.compact_edge
  obtain ⟨m, s, f, k, b⟩ :=
    reparam_bicollar (M := heightSplitting.Y) (A := freeBoundary) separatorCut.tube
    (split_atlas West.attachment).tube_local separatorCut.isOpenEmbedding_tube.injective hd d.prop.2
  have move : m.f ∘ separatorCut.j = vertexInSeparator 3 := by
    funext x
    rw [comp_apply]
    by_cases n : x ∈ range (vertex 3).body.collar.map
    · obtain ⟨⟨x, t⟩, rfl⟩ := n
      rw [removedVertex, removedVertex_cuff, b, ← ungappedVertex_shift, removedVertex_cuff]
    rw [f _ (removedVertex_run n), removedVertex, ungappedVertex_out 3 _ n]
  refine ⟨m, ?_, ?_⟩
  · erw [range_comp, exteriorInteriorMap_range, westComplement_range, ← move,
        image_compl_eq ⟨m.inj, s⟩]
    exact congrArg _ (range_comp ..).symm
  rintro _ ⟨x, h, rfl⟩
  by_cases e : separatorCut.i x ∈ range separatorCut.tube
  · obtain ⟨⟨y, t⟩, rfl⟩ := (separatorCut.mem_tube_left x).mp e
    have w : d < t :=
      lt_of_not_ge (mt (WestDecomposition.cutBody.collar.mem_truncation_iff d y t).mpr h)
    change m.f (separatorCut.i _) = separatorCut.i _
    rw [← separatorCut.tube_neg]
    exact k y _ (neg_le_neg (show d.val ≤ _ from w.le))
  exact f _ e

lemma exterior_inSeparator {d} (hd : 0 < d) (safe : trimImage ⊆ outsideCollar d) :
    AvoidsRemovedVertex := by
  obtain ⟨m, g, h⟩ := slide d hd
  rw [AvoidsRemovedVertex, ← g]
  intro y hy
  obtain ⟨x, rfl⟩ := outsideCollar_exteriorInteriorMap d (safe hy)
  exact ⟨x, h _ (safe hy)⟩

lemma exterior_compressesComplement {d} (hd : 0 < d) (safe : trimImage ⊆ outsideCollar d)
    (h : ∃ q : Manifold.Collars.EmbeddingIsotopy exterior.toCollaredPiece.inside.toOpenManifold,
        q.CompressesTo (exteriorInteriorMap ⁻¹' trimImage)) :
    CompressesComplement := by
  obtain ⟨q, v⟩ := h
  obtain ⟨m, g, h⟩ := slide d hd
  choose i w using fun x => g.ge (mem_range_self x)
  have j := m.inj.comp exteriorInteriorMap_inj
  have inj : Injective i :=
    fun _ _ e => westComplement.inclusion.inj (by rw [← w, ← w, e])
  have onto : Surjective i := by
    intro y
    obtain ⟨x, a⟩ := g.le (mem_range_self y)
    exact ⟨x, j ((w _).trans a)⟩
  have loc : westComplement.interior.atlas.LocalDiffeo exterior.toCollaredPiece.inside.atlas i := by
    intro x
    apply SmoothStructure.cancel_left (SmoothStructure.LocalDiffeo.comp exteriorInSeparatorReg
        m.preservesOrientation.regular _) j
    erw [show (m.f ∘ exteriorInteriorMap) ∘ i = _ from funext w]
    exact westComplement.inclusion.preservesOrientation.regular x
  obtain ⟨p, k⟩ := q.pull i loc inj (fun _ _ _ => onto _)
  have uw (x) : x ∈ complementImage ↔ i x ∈ exteriorInteriorMap ⁻¹' trimImage := by
    change westComplement.inclusion.f x ∈ trimImage ↔ exteriorInteriorMap (i x) ∈ trimImage
    constructor
    · intro a
      rwa [m.inj ((w x).trans (h _ (safe a)).symm)]
    intro a
    rwa [← w, comp_apply, h _ (safe a)]
  exact ⟨p, fun t x hx => (uw _).mpr (by rw [k]; exact v.maps t ((uw x).mp hx)),
    fun x => (uw _).mpr (by rw [k]; exact v.into _)⟩

def freeIndex (i : FreeIndex) : VerticalPort :=
  ![inl 0, inr (inl Pants.A), inr (inr Pants.A)] i

lemma free (i x) : faceGluing.free (i, x) = inl (verticalCharts.chart (freeIndex i) x) := by
  refine (realizes_faceGluing.free.map_chart i x).trans ?_
  change nodePieceCharts.chart _ ((1 : TorusMatrix).act x) = _
  rw [TorusMatrix.one_act]
  fin_cases i <;> rfl

lemma free_edge (i x t) :
    exteriorGluing.L.point (verticalPieces.collar.map (verticalCharts.chart (freeIndex i) x, t)) =
      WestDecomposition.cutBody.collar.map ((i, x), t) := by
  rw [faceQuotient.map_freeCollar]
  change _ = faceProjection (nodePieces.collar.map (faceGluing.free (i, x), t))
  rw [free]
  rfl

lemma free_neq (i x y) : verticalCharts.chart (freeIndex i) x ≠ verticalTori y := by
  have a : ∀ i j, freeIndex i ≠ verticalIndexB j ∧ freeIndex i ≠ verticalIndexC j := by decide
  rcases y with ⟨j,z⟩|⟨j,z⟩
  · exact fun e => (a i j).1 (Prod.mk.inj (verticalCharts.equiv.injective e)).1
  exact fun e => (a i j).2 (Prod.mk.inj (verticalCharts.equiv.injective e)).1

abbrev verticalInterior := verticalPieces.inner.domain

lemma tags (y) : (∃ i x, verticalCharts.chart (freeIndex i) x = y) ∨ y ∈ range verticalTori := by
  have a : ∀ j, (∃ i, j = freeIndex i) ∨ (∃ i, j = verticalIndexB i) ∨ (∃ i, j = verticalIndexC i) := by decide
  obtain ⟨⟨j, x⟩, rfl⟩ := verticalCharts.equiv.surjective y
  rcases a j with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨inl (i, x), rfl⟩
  exact .inr ⟨inr (i, x), rfl⟩

def pageImage := range (exteriorInSeparator ∘ exteriorGluing.R.point)

def verticalMap := exteriorInSeparator ∘ exteriorGluing.L.point

lemma pageImage_iff (y) : y ∈ pageImage ↔ ∃ c, y ∈ range (pageInSeparator c) := by
  constructor
  · rintro ⟨x|x,rfl⟩
    · exact ⟨false, _, congrArg exteriorInSeparator (pageInExteriorB x)⟩
    exact ⟨true, _, congrArg exteriorInSeparator (pageInExteriorC x)⟩
  rintro ⟨(_|_),x,rfl⟩ <;> exact ⟨_,rfl⟩

lemma pageImage_trimImage : pageImage ⊆ trimImage := by
  intro y h
  obtain ⟨c, x, rfl⟩ := (pageImage_iff _).mp h
  exact (trimImage_iff _).mpr ⟨_, walk_sideInSeparator c x⟩

lemma verticalMap_inj : Injective verticalMap :=
  exteriorInSeparatorEmb.injective.comp exteriorGluing.L.emb.injective

lemma verticalMap_pageImage (x) : verticalMap x ∈ pageImage ↔
    ∃ y, x = verticalPieces.collar.boundary (verticalTori y) := by
  constructor
  · rintro ⟨w, e⟩
    obtain ⟨y, h, -⟩ :=
      (exteriorGluing.intersect_iff ..).mp (exteriorInSeparatorEmb.injective e.symm)
    exact ⟨y, h.symm⟩
  rintro ⟨y, rfl⟩
  exact ⟨_, congrArg exteriorInSeparator ((exteriorGluing.intersect_iff ..).mpr ⟨y, rfl, rfl⟩).symm⟩

lemma pageImage_avoids (i x t) :
    verticalMap (verticalPieces.collar.map (verticalCharts.chart (freeIndex i) x, t)) ∉
      pageImage := by
  rw [verticalMap_pageImage]
  rintro ⟨y, h⟩
  exact free_neq i x y (Prod.mk.inj (verticalPieces.collar.emb.injective h)).1

lemma pageImage_outsideCollar (d) : pageImage ⊆ outsideCollar d := by
  rintro _ ⟨x, rfl⟩
  refine ⟨_, ?_, rfl⟩
  rintro ⟨⟨⟨i, y⟩, t⟩, -, h⟩
  exact pageImage_avoids i y t ⟨x, congrArg exteriorInSeparator ((free_edge i y t).trans h).symm⟩

lemma verticalMap_outsideCollar (d x)
    (h : ∀ i y t, t ≤ d → verticalPieces.collar.map (verticalCharts.chart (freeIndex i) y, t) ≠ x) :
    verticalMap x ∈ outsideCollar d := by
  refine ⟨_, ?_, rfl⟩
  rintro ⟨⟨⟨i, y⟩, t⟩, g, k⟩
  exact h i y t g.2 (exteriorGluing.L.emb.injective ((free_edge i y t).trans k))

def verticalTrim := verticalMap ⁻¹' trimImage

def interiorTrim := verticalPieces.inner.f ⁻¹' verticalTrim

lemma verticalTrim_open : IsOpen verticalTrim :=
  trimImage_open.preimage (exteriorInSeparatorEmb.continuous.comp exteriorGluing.L.emb.continuous)

lemma enters_not_free (i y x)
    (a : WestDecomposition.cutBody.inner.f x = exteriorGluing.L.point
        (verticalPieces.collar.boundary (verticalCharts.chart (freeIndex i) y))) :
    False := WestDecomposition.cutBody.inner_not_boundary x ⟨(i, y),
        (a.trans (free_edge i y 0)).symm⟩

lemma enters (x z)
    (a : WestDecomposition.cutBody.inner.f x = exteriorGluing.L.point z) :
    (∃ u, x = exteriorGluing.L.inside u ∧ z = verticalPieces.inner.f u) ∨
      ∃ y, z = verticalPieces.collar.boundary (verticalTori y) := by
  rcases verticalPieces.inner_or_boundary z with ⟨u,rfl⟩|⟨y,rfl⟩
  · exact .inl ⟨u, WestDecomposition.cutBody.inner.open_emb.injective
      (a.trans (exteriorGluing.L.formula u).symm), rfl⟩
  rcases tags y with ⟨i,w,rfl⟩|⟨t,rfl⟩
  · exact (enters_not_free i w x a).elim
  exact .inr ⟨_, rfl⟩

lemma enters_pageImage (x) (b : x ∉ range exteriorGluing.L.inside) :
    exteriorInteriorMap x ∈ pageImage := by
  rcases exteriorGluing.cover (WestDecomposition.cutBody.inner.f x) with ⟨z,g⟩|⟨y,k⟩
  · rcases enters x z g.symm with ⟨u,rfl,-⟩|k
    · exact (b (mem_range_self u)).elim
    rw [exteriorInteriorMap, comp_apply, ← g]
    exact (verticalMap_pageImage z).mpr k
  exact ⟨y, congrArg exteriorInSeparator k⟩

lemma enters_trimImage (x) :
    exteriorInteriorMap (exteriorGluing.L.inside x) ∈ trimImage ↔ x ∈ interiorTrim := by
  rw [exteriorInteriorMap, comp_apply, exteriorGluing.L.formula]
  exact Iff.rfl

def FixedNearCuffs (q : Manifold.Collars.EmbeddingIsotopy verticalInterior) : Prop :=
  ∀ y, ∀ᶠ z in 𝓝 (verticalPieces.collar.boundary (verticalTori y)),
    ∀ x, verticalPieces.inner.f x = z → ∀ t, q.f t x = x

lemma exterior_isotopy (q : Manifold.Collars.EmbeddingIsotopy verticalInterior)
    (a : FixedNearCuffs q)
    (d : q.CompressesTo interiorTrim) :
    ∃ p : Manifold.Collars.EmbeddingIsotopy exterior.toCollaredPiece.inside.toOpenManifold,
      p.CompressesTo (exteriorInteriorMap ⁻¹' trimImage) := by
  let F := {z | ∀ x, verticalPieces.inner.f x = z → ∀ t, q.f t x = x}
  let K := WestDecomposition.cutBody.inner.f ⁻¹' (exteriorGluing.L.point '' (interior F)ᶜ)
  have c : IsClosed K :=
    (exteriorGluing.L.emb.isClosedMap _ isOpen_interior.isClosed_compl).preimage
      WestDecomposition.cutBody.inner.open_emb.continuous
  have b : K ⊆ range exteriorGluing.L.inside := by
    rintro z ⟨y, n, g⟩
    rcases enters z y g.symm with ⟨x,rfl,-⟩|⟨w,rfl⟩
    · exact mem_range_self _
    exact (n (mem_interior_iff_mem_nhds.mpr (a w))).elim
  have stay (x) (n : exteriorGluing.L.inside x ∉ K) (t) : q.f t x = x := by
    have i : verticalPieces.inner.f x ∈ interior F := by
      by_contra e
      exact n ⟨_, e, (exteriorGluing.L.formula x).symm⟩
    exact interior_subset i x rfl t
  obtain ⟨p, l, o⟩ := q.push (B := exterior.toCollaredPiece.inside.toOpenManifold) _
    exteriorGluing.L.reg exteriorGluing.L.openEmb.injective K c b stay

  refine ⟨p, ?_, ?_⟩
  · intro t x hx
    by_cases h : x ∈ K
    · obtain ⟨x, rfl⟩ := b h
      rw [l]
      exact (enters_trimImage _).mpr (d.maps t ((enters_trimImage _).mp hx))
    rwa [o x h]
  intro x
  by_cases h : x ∈ range exteriorGluing.L.inside
  · obtain ⟨x, rfl⟩ := h
    rw [l]
    exact (enters_trimImage _).mpr (d.into x)
  rw [o x (fun g => h (b g))]
  exact pageImage_trimImage (enters_pageImage x h)

end ExteriorCoords
end

/-! ## Reading the vertical through the q fill -/

open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus
open Western.PrismCut Lattice.DoubleCover Lattice.FaceDecomposition Lattice.CircleProduct
  Lattice.WestDecomposition.CutCollar Lattice.BoundaryAssembly
namespace ExteriorCoords

abbrev VerticalBundles :=
  CircleProduct.Space FourthHoleFilling.pants ⊕ (CircleProduct.Space Pants.pants ⊕
      CircleProduct.Space Pants.pants)

def bundlePoint (a : Circle) : CoveringSurface → VerticalBundles
  | .inl w => inl (FourthHoleFilling.includeProduct (a,w))
  | .inr (.inl x) => inr (inl (a,x))
  | .inr (.inr x) => inr (inr (a,x))

lemma bundlePoint_eq_verticalMap (a w) :
    verticalMap (bundlePoint a w) = West.attachment.p (Surgery.cutProjection
        (inl (verticalHomeomorph.symm (a, w)))) := by
  refine (split_left West.attachment (inl (bundlePoint a w))).trans ?_
  rcases w with w|w|w
  · exact AttachingRegions.BoundaryGluing.projection_apply West.attachment (inl (inl (inl (a, w))))
  · exact AttachingRegions.BoundaryGluing.projection_apply West.attachment (inr (inl (inl (a, w))))
  exact AttachingRegions.BoundaryGluing.projection_apply West.attachment (inr (inl (inr (a, w))))

def AvoidsPCollar (w : CoveringSurface) : Prop :=
  ∀ x t, w ≠ inl (coverCollar portPlus x t)

lemma freeCollar_in_west (x t) :
    (Surgery.cutGluing.freeCollar BoundaryAssembly.pieces).map (inl x, t) =
    inl (verticalHomeomorph.symm (x.1, inl (coverCollar portPlus x.2 t))) := by
  change BoundaryAssembly.pieces.collar.map (Surgery.cutGluing.free _, _) = _
  erw [(Surgery.cutMatching.realizes_gluing BoundaryAssembly.pieceCharts remainingCharts
        Surgery.cutCharts).free.map_chart (inl ()) x]
  rw [free_left.1, free_left.2, TorusMatrix.one_act]
  rfl

lemma unchanged_in_west (a) {w} (c : AvoidsPCollar w) :
    Surgery.cutProjection (inl (verticalHomeomorph.symm (a, w))) ∉
      range (reunion.pairedCollar Surgery.cutBody).map := by
  rintro ⟨⟨s, t⟩, h⟩
  have e :
      (Surgery.cutGluing.freeCollar BoundaryAssembly.pieces).map (s, t) =
        inl (verticalHomeomorph.symm (a, w)) := by
    apply Surgery.cutQuotient.model.injective_off_seam (Surgery.cutGluing.freeCollar_not_seams
        BoundaryAssembly.pieces (s, t))
    refine (Surgery.cutQuotient.map_freeCollar (s, t)).symm.trans ?_
    cases s <;> exact h
  rcases s with s|s
  · rw [freeCollar_in_west] at e
    exact c _ _ (Prod.mk.inj (verticalHomeomorph.symm.injective (Sum.inl_injective e.symm))).2
  rw [collar_right] at e
  cases e

abbrev westCollar := heightSplitting.westPiece.body.collar

lemma bundlePoint_eq (a) {w} (c : AvoidsPCollar w) :
    westCollar.boundary (verticalMap (bundlePoint a w)) = West.attachment.i
      (verticalCollar.boundary (a, w)) := by
  rw [bundlePoint_eq_verticalMap]
  refine (West.attachment.collar_cut _ 0).trans (congrArg West.attachment.i ?_)
  change (cutCorner West.atlasCompatible).blue.boundary _ = _
  rw [free_boundary, show insertCylinder West.atlasCompatible (inl (Surgery.cutProjection _)) =
      Surgery.closeCut West.atlasCompatible _
      from congrArg (Surgery.closeCut West.atlasCompatible) ((reunion.pairedCollar Surgery.cutBody).reparam_off
        (unchanged_in_west a c) CollarShift.shift), closeCut_project]
  change West.decomposition.rounding Rounding.standard corner
    (West.decomposition.i (verticalHomeomorph (verticalHomeomorph.symm _)), _) = _
  rw [Homeomorph.apply_symm_apply, CollarGluing.rounding_left_zero]

abbrev BaseSurfaces :=
  FourthHoleFilling.pants.complement ⊕ (Pants.pants.complement ⊕ Pants.pants.complement)

def includeSurface : CoveringSurface → BaseSurfaces :=
  Sum.map (_root_.Set.inclusion FourthHoleFilling.unfilled_subset) id

def projectSurface : VerticalBundles → BaseSurfaces
  | .inl (_,w) => inl w
  | .inr (.inl (_,w)) => inr (inl w)
  | .inr (.inr (_,w)) => inr (inr w)

lemma row_projectSurface (a w) : projectSurface (bundlePoint a w) = includeSurface w := by
  rcases w with w|w|w <;> rfl

lemma row_projectSurface_all (z w) (e : projectSurface z = includeSurface w) :
    ∃ a, bundlePoint a w = z := by
  rcases z with ⟨a,x⟩|⟨a,x⟩|⟨a,x⟩ <;> rcases w with w|w|w <;> cases e
  · obtain ⟨⟨b, y⟩, f⟩ := FourthHoleFilling.twist.surjective (a, w)
    obtain rfl : y = w := congrArg Prod.snd f
    exact ⟨b, congrArg (inl ∘ Prod.map id (_root_.Set.inclusion FourthHoleFilling.unfilled_subset))
        f⟩
  · exact ⟨_, rfl⟩
  exact ⟨_, rfl⟩

def endIndex (c : Bool) : FreeIndex := cond c 2 1

def attachedCollar (c : Bool) (i : FreeIndex) (x : Circle) (t : Half) : CoveringSurface :=
  ![inl (coverCollar (FourthHoleFilling.freePort (ExteriorCoords.endIndex c)) x t),
    inr (inl (baseCollar (cusp c) x t)), inr (inr (baseCollar (cusp c) x t))] i

lemma attachedCollar_at (c i x a t) :
    Lattice.vertical.collar.map ((Western.ends c).boundaryMap (unfilledCuff c (i, (a, x))), t) =
      (a, attachedCollar c i x t) := by
  fin_cases i <;> cases c <;> rfl

lemma attachedCollar_avoidsPCollar (c i x t) : AvoidsPCollar (attachedCollar c i x t) := by
  intro u v e
  fin_cases i
  · have g :
        coverCollar (FourthHoleFilling.freePort (ExteriorCoords.endIndex c)) x t =
          coverCollar portPlus u v :=
      Sum.inl_injective e
    exact FourthHoleFilling.filled_port_notMem ⟨_, (Prod.mk.inj (Prod.mk.inj
      (fourHoledSphere.collaredSurface.collar.emb.injective g)).1).1⟩
  · cases e
  cases e

lemma attachedCollar_sideParam (c i a x t) (h : t < quarter) :
    sideInWest c (sideParam c (i, (a, x)) (ClosedBand.left t)) =
      westCollar.boundary (verticalMap (bundlePoint a (attachedCollar c i x t))) := by
  rw [inWest_low c _ _ h.le, bundlePoint_eq a (attachedCollar_avoidsPCollar c i x t)]
  refine congrArg _ ?_
  refine (outerCollar_cuff _ _ _ 0).trans ?_
  rw [attachedCollar_at]
  rfl

lemma attachedCollar_sideInSeparator (z : VerticalBundles) (c i x t) (h : t < quarter)
    (e : projectSurface z = includeSurface (attachedCollar c i x t)) :
    verticalMap z ∈ range (sideInSeparator c) := by
  obtain ⟨a, rfl⟩ := row_projectSurface_all _ _ e
  obtain ⟨y, f⟩ := trimInBoundary_low width c (i, (a, x)) t h
  refine (sideInSeparator_iff ..).mpr ⟨y, ?_⟩
  rw [f, attachedCollar_sideParam c i a x t h]

def freeCollar (i : FreeIndex) (x : Circle) (t : Half) : CoveringSurface :=
  ![inl (coverCollar (FourthHoleFilling.freePort 0) x t),
    inr (inl (baseCollar Pants.A x t)), inr (inr (baseCollar Pants.A x t))] i

def torusCoords (x : Angles) : VerticalPort → Angles
  | .inl i => (TorusMatrix.shear (height0 i)).act x
  | .inr (.inl i) => (TorusMatrix.shear (height1 i)).act x
  | .inr (.inr i) => (TorusMatrix.shear (height2 i)).act x

lemma projectSurface_vert (c i x t) :
    projectSurface (WestDecomposition.verticalPieces.collar.map
        (WestDecomposition.verticalCharts.chart (verticalIndex c i) x, t)) =
      includeSurface (attachedCollar c i (torusCoords x (verticalIndex c i)).2 t) := by
  fin_cases i <;> cases c <;> rfl

lemma projectSurface_free (i x t) :
    projectSurface (WestDecomposition.verticalPieces.collar.map
        (WestDecomposition.verticalCharts.chart (freeIndex i) x, t)) =
      includeSurface (freeCollar i (torusCoords x (freeIndex i)).2 t) := by
  fin_cases i <;> rfl

/-!
## The arm lift

Continue a choice of lift through the strip rectangle by reading the center corresponding to
q under the actual transport.
-/
open Western.Transport Western.PlanarSection Manifold.Surface.RiemannSphere
  Manifold.Surface.Squaring

def liftCoords := fun w => (project w, PunctureCenters.coverCenter w)

lemma liftCoords_emb : IsClosedEmbedding liftCoords := by
  refine (collaredCover.isLocalHomeomorph.continuous.prodMk
      PunctureCenters.continuous_coverCenter).isClosedEmbedding ?_
  intro v w e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  rcases lift_eq_or_otherLift w v e₁ with h|rfl
  · exact h
  have g := liftCenters_gap w
  rw [e₂, dist_self] at g
  exact False.elim ((not_le.mpr (by norm_num : (0 : ℝ) < 1/1000)) g)

abbrev angleInterval := PrismCut.width.strip

abbrev angleParam := PrismCut.width.height

lemma angleInterval_connected : PreconnectedSpace angleInterval :=
  Subtype.preconnectedSpace isPreconnected_Ioo

lemma angleParam_cont : Continuous angleParam :=
  continuous_subtype_val.subtype_mk _

lemma angleParam_admissible (c v) : AdmissibleAngle c (angleParam v) :=
  admissible _ _ (abs_lt.mpr (includeAngle v).prop).le

section
variable (c : Bool)

abbrev armCoords (v) (r : ClosedBand) := (angleChart c (angleParam v), r)

abbrev armPoint (v r) := annulusMap c (armCoords c v r)

lemma leg_con : Continuous (uncurry (armCoords c)) :=
  (((route_con c).comp angleParam_cont).comp continuous_fst).prodMk continuous_snd

lemma exists_lift (v : angleInterval) (r) :
    ∃ w, project w = armPoint c v r ∧
      MovesHoles (liftedParameter c v.val) w (transportFromCuff c (armCoords c v r)) :=
  (sideFiber_fiberEmbedding c v.val r).transportsPage.follow _ rfl

def lift (v r) := (ExteriorCoords.exists_lift c v r).choose

lemma lift_h (v r) : project (lift c v r) = armPoint c v r :=
  (ExteriorCoords.exists_lift c v r).choose_spec.1

lemma lift_pass (v r) :
    MovesHoles (liftedParameter c v.val) (lift c v r) (transportFromCuff c (armCoords c v r)) :=
  (ExteriorCoords.exists_lift c v r).choose_spec.2

lemma lift_con : Continuous (uncurry (lift c)) := by
  apply liftCoords_emb.isEmbedding.continuous_iff.mpr
  have h (z : angleInterval × ClosedBand) :
      (liftCoords ∘ uncurry (lift c)) z = (armPoint c z.1 z.2,
        transportFromCuff c (armCoords c z.1 z.2) (PunctureCenters.coverCenter (liftedParameter c z.1.val))) :=
    Prod.ext (lift_h ..) (lift_pass c z.1 z.2).liftCenter.symm
  rw [funext h]
  exact ((annulusMap_emb c).continuous.comp (leg_con c)).prodMk (transportFromCuff_con c
    (leg_con c) (PunctureCenters.continuous_coverCenter.comp ((Transport.lift_con c).comp
      (continuous_subtype_val.comp continuous_fst))))

lemma lift_low (v) : lift c v Transport.lowerEnd = liftedParameter c v.val := by
  apply liftCoords_emb.injective
  refine Prod.ext ((lift_h ..).trans ((annulusMap_low ..).trans (liftedParameter_base ..).symm)) ?_
  refine (lift_pass c v Transport.lowerEnd).liftCenter.symm.trans ?_
  rw [transportFromCuff_early]
  · rfl
  change Transport.lowerEnd.val ≤ -5/8
  rw [lowerEnd_val]; norm_num

lemma initialLift_re_pos : 0 < (coverCoord (liftedParameter c 0)).re := by
  cases c
  · rw [liftedParameter, coverCoord_B, unitTurn, zero_div, mul_zero, Circle.exp_zero]
    change 0 < ((1/8 : ℝ) • Real.exp (CollarWidth.half.width*0) • (1 : ℂ)).re
    norm_num
  rw [liftedParameter, coverCoord_pos]
  exact root_re_pos _

lemma lift_shallow (v r) :
    0 < (baseCoord (armPoint c v r)).re ∧ ‖baseCoord (armPoint c v r)‖ < 1 :=
  (angleParam_admissible c v).rightHalfPlane r

lemma lift_sq (v r) :
    square (coverCoord (lift c v r)) = baseCoord (armPoint c v r) := by
  rw [← project_coord, lift_h]

lemma lift_re_pos (v r) : 0 < (coverCoord (lift c v r)).re := by
  let g : angleInterval × ClosedBand → ℝ := Complex.re ∘ coverCoord ∘ uncurry (lift c)
  have h : Continuous g :=
    Complex.continuous_re.comp (coverCoord_closedEmbedding.continuous.comp (ExteriorCoords.lift_con c))
  have p : 0 < g (PrismCut.width.center, Transport.lowerEnd) := by
    change 0 < (coverCoord (lift c PrismCut.width.center Transport.lowerEnd)).re
    rw [lift_low]
    exact initialLift_re_pos c
  have := angleInterval_connected
  by_contra! n
  obtain ⟨⟨u, s⟩, -, e⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (v, r)) (mem_univ _) h.continuousOn (show (0 : ℝ) ∈ _ from ⟨n, p.le⟩)
  change (coverCoord (lift c u s)).re = 0 at e
  have a := (lift_shallow c u s).1
  rw [← lift_sq, square, sq, Complex.mul_re, e] at a
  nlinarith

lemma lift_branch (v r) :
    coverCoord (lift c v r) = liftedRadius c true (angleParam v) r := by
  have p := lift_re_pos c v r
  have q := branch_pos true (lift_shallow c v r).1
  change _ = branch true (baseCoord (armPoint c v r))
  have e : coverCoord (lift c v r) ^ 2 = branch true (baseCoord (armPoint c v r)) ^ 2 :=
    (lift_sq ..).trans (square_sqrt _).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with f|f
  · exact f
  · rw [f, Complex.neg_re] at p; linarith

def holeCenter (i : FreeIndex) (v r) := Western.holeCenter (lift c v r) i.succ

lemma holeCenter_avoidsPCollar (i v r) : AvoidsPCollar (ExteriorCoords.holeCenter c i v r) := by
  intro x t e
  fin_cases i
  · have h : otherLift (lift c v r) = coverCollar portPlus x t := Sum.inl_injective e
    have k : 0 < (coverCoord (otherLift (lift c v r))).re := by
      rw [h, coverCoord_pos]; exact root_re_pos _
    rw [liftCoord_otherLift, Complex.neg_re] at k
    linarith [lift_re_pos c v r]
  · cases e
  cases e

lemma holeCenter_sideParam (i a v r) :
    sideInWest c (sideParam c (armChart c (v, i, a)) r) =
      westCollar.boundary (verticalMap (bundlePoint a (ExteriorCoords.holeCenter c i v r))) := by
  rw [inWest_arm, bundlePoint_eq a (holeCenter_avoidsPCollar c i v r)]
  have t := liftedParameter_cuff c v.val i.succ a 0
  rw [endLabel_unfilledIndex] at t
  change _ = unfilledBoundaryPoint c (armChart c (v, i, a)) at t
  rw [← t]
  exact congrArg West.attachment.i ((sideFiber_fiberEmbedding c v.val r).cuff
    (lift_pass c v r) (lift_h c v r) i.succ a 0)

lemma holeCenter_sideInSeparator (z : VerticalBundles) (i v r)
    (e : projectSurface z = includeSurface (ExteriorCoords.holeCenter c i v r)) :
    verticalMap z ∈ range (sideInSeparator c) := by
  obtain ⟨a, rfl⟩ := row_projectSurface_all _ _ e
  obtain ⟨y, f⟩ := trimInBoundary_arm PrismCut.width c (v, i, a) r
  refine (sideInSeparator_iff ..).mpr ⟨y, ?_⟩
  rw [f, holeCenter_sideParam]

end

/-! ## Exact deck -/

def sideRegion (c : Bool) : Set BaseSurfaces :=
  {z | (∃ i x t, t < quarter ∧ z = includeSurface (attachedCollar c i x t)) ∨
       ∃ i v r, z = includeSurface (ExteriorCoords.holeCenter c i v r)}

lemma sideRegion_in (z : VerticalBundles) {c} (h : projectSurface z ∈ sideRegion c) :
    verticalMap z ∈ range (sideInSeparator c) := by
  rcases h with ⟨i,x,t,l,e⟩|⟨i,v,r,e⟩
  · exact attachedCollar_sideInSeparator _ _ _ _ _ l e
  exact holeCenter_sideInSeparator _ _ _ _ _ e

lemma sideRegion_eq (c) :
    range (sideInSeparator c) = range (pageInSeparator c) ∪ verticalMap ''
      (projectSurface ⁻¹' sideRegion c) := by
  ext y
  constructor
  · intro h
    obtain ⟨x, e⟩ := (sideInSeparator_iff ..).mp h
    have j := westCollar.isClosedEmbedding_boundary.injective
    rcases trimInBoundary_span PrismCut.width c x with ⟨z,g⟩|⟨⟨i,a,b⟩,t,l,g⟩|⟨⟨v,i,a⟩,r,g⟩
    · rw [g] at e
      exact Or.inl ⟨z, j ((e.trans (boundaryInWest_inner filledSplitting ..)).symm)⟩
    · rw [g, attachedCollar_sideParam c _ _ _ _ l] at e
      exact Or.inr ⟨_, Or.inl ⟨_, _, _, l, row_projectSurface ..⟩, j e.symm⟩
    rw [g, holeCenter_sideParam] at e
    exact Or.inr ⟨_, Or.inr ⟨_, _, _, row_projectSurface ..⟩, j e.symm⟩
  rintro (⟨x,rfl⟩|⟨z,h,rfl⟩)
  · exact walk_sideInSeparator ..
  exact sideRegion_in _ h

def projectedTrim := ⋃ c, sideRegion c

lemma boundary_mem_projectedTrim (y) :
    projectSurface (WestDecomposition.verticalPieces.collar.boundary (verticalTori y)) ∈
      projectedTrim := by
  apply mem_iUnion.mpr
  rcases y with ⟨i,x⟩|⟨i,x⟩
  · exact ⟨_, Or.inl ⟨_, _, _, quarter_pos, projectSurface_vert false i x 0⟩⟩
  exact ⟨_, Or.inl ⟨_, _, _, quarter_pos, projectSurface_vert true i x 0⟩⟩

lemma trimImage_eq :
    trimImage = pageImage ∪ verticalMap '' (projectSurface ⁻¹' projectedTrim) := by
  ext y
  constructor
  · intro h
    obtain ⟨c, h⟩ := (trimImage_iff _).mp h
    rw [sideRegion_eq] at h
    rcases h with h|⟨z,g,rfl⟩
    · exact Or.inl ((pageImage_iff _).mpr ⟨_, h⟩)
    exact Or.inr ⟨z, mem_iUnion.mpr ⟨c, g⟩, rfl⟩
  rintro (h|⟨z,h,rfl⟩)
  · exact pageImage_trimImage h
  obtain ⟨c, g⟩ := mem_iUnion.mp h
  exact (trimImage_iff _).mpr ⟨_, sideRegion_in z g⟩

lemma verticalTrim_iff (z : VerticalBundles) :
    z ∈ verticalTrim ↔ projectSurface z ∈ projectedTrim := by
  rw [verticalTrim, trimImage_eq]
  constructor
  · rintro (h|⟨w,g,e⟩)
    · obtain ⟨y, rfl⟩ := (verticalMap_pageImage _).mp h
      exact boundary_mem_projectedTrim y
    exact verticalMap_inj e ▸ g
  exact fun h => Or.inr ⟨_, h, rfl⟩

lemma includeSurface_inj : Injective includeSurface := by
  rintro (x|x) (y|y) e
  · exact congrArg _ (inclusion_injective FourthHoleFilling.unfilled_subset (Sum.inl_injective e))
  · cases e
  · cases e
  exact congrArg _ (Sum.inr_injective e)

lemma freeCollar_base (i x t) :
    ∃ y, covering.projection (freeCollar i x t) = baseCollar Pants.A y t := by
  fin_cases i
  · exact ⟨_, project_collar (portA, x) t⟩
  · exact ⟨_, rfl⟩
  exact ⟨_, rfl⟩

lemma attachedCollar_base (c i x t) :
    ∃ y, covering.projection (attachedCollar c i x t) = baseCollar (cusp c) y t := by
  fin_cases i
  · cases c
    · exact ⟨_, project_collar (portB, x) t⟩
    exact ⟨_, project_collar (portMinus, x) t⟩
  · exact ⟨_, rfl⟩
  exact ⟨_, rfl⟩

lemma freeCollar_out (i x t) :
    includeSurface (freeCollar i x t) ∉ projectedTrim := by
  obtain ⟨y, e⟩ := freeCollar_base i x t
  intro h
  obtain ⟨c, g⟩ := mem_iUnion.mp h
  rcases g with ⟨j,u,s,-,f⟩|⟨j,v,r,f⟩
  · obtain ⟨q, d⟩ := attachedCollar_base c j u s
    rw [includeSurface_inj f, d] at e
    have ce : cusp c = Pants.A := (Prod.mk.inj (Prod.mk.inj
      (Pants.pants.collaredSurface.collar.emb.injective e)).1).1
    cases c <;> cases ce
  rw [includeSurface_inj f, ExteriorCoords.holeCenter, holeCenter_base, lift_h] at e
  exact (angleParam_admissible c v).transportAt.clear _ _ _ e

lemma trimImage_subset_outsideCollar (d) : trimImage ⊆ outsideCollar d := by
  rw [trimImage_eq]
  rintro y (h|⟨z,g,rfl⟩)
  · exact pageImage_outsideCollar _ h
  apply verticalMap_outsideCollar
  rintro i x t - rfl
  exact freeCollar_out _ _ _ (projectSurface_free i x t ▸ (show _ ∈ projectedTrim from g))

lemma trim_avoids_removedVertex : AvoidsRemovedVertex :=
  exterior_inSeparator quarter_pos (trimImage_subset_outsideCollar _)

end ExteriorCoords

end Decomposition.Compression

end

end OAI.Geometry.ExoticSphere
