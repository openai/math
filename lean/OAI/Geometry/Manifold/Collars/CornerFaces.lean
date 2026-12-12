import OAI.Geometry.Manifold.Cutting.OppositeOrientations
import OAI.Geometry.Manifold.Gluing.TripleGluing
import OAI.Geometry.Manifold.OrientedEmbeddings

/-!
A cut of a compact body gives embeddings of its corner faces with the induced boundary orientations.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Function Set Filter _root_.Topology

variable {n : ℕ}

lemma CompactPiece.boundaryCompact {K : OpenManifold n} (a : RegionOver K) (hc : CompactSpace a.X) :
    CompactSpace K.X :=
  a.manifold.collar.isClosedEmbedding_boundary.compactSpace

def CompactPiece.fromRegion (a : Region n) (w : Orientation.Field a.manifold.inner.domain)
    (hc : CompactSpace a.X) :
    CompactPiece n :=
  @CompactPiece.mk _ _ ⟨a.overBoundary, hc, w⟩ (CompactPiece.boundaryCompact a.overBoundary hc)

namespace CornerFaces

variable {a : Region (n+1)} {K : OpenManifold n} {r b : RegionOver K} [CompactSpace K.X]
variable (c : RoundedCorner a r b)

abbrev leftFace := c.roundedEquiv.boundaryMap ∘ c.gluing.i

abbrev rightFace := c.roundedEquiv.boundaryMap ∘ c.gluing.j

lemma red_embedding : IsClosedEmbedding (leftFace c) :=
  c.roundedEquiv.boundaryMap.toHomeomorph.isClosedEmbedding.comp c.gluing.pushout.closed_left

lemma blue_embedding : IsClosedEmbedding (rightFace c) :=
  c.roundedEquiv.boundaryMap.toHomeomorph.isClosedEmbedding.comp c.gluing.pushout.closed_right

lemma red_regular :
    r.manifold.inner.domain.atlas.LocalDiffeo a.boundary.atlas (leftFace c ∘ r.manifold.inner.f) :=
  c.smooth.red.comp c.roundedEquiv.boundaryMap.isLocalDiffeomorph

lemma blue_regular :
    b.manifold.inner.domain.atlas.LocalDiffeo a.boundary.atlas (rightFace c ∘ b.manifold.inner.f) :=
  c.smooth.blue.comp c.roundedEquiv.boundaryMap.isLocalDiffeomorph

def compactPiece (w : Orientation.Field a.manifold.inner.domain) (hc : CompactSpace a.X) :
    CompactPiece n :=
  letI := CompactPiece.boundaryCompact a.overBoundary hc
  ⟨_, ⟨r, (red_embedding c).compactSpace, Orientation.redFace c w⟩⟩

def compactBody (w : Orientation.Field a.manifold.inner.domain) (hc : CompactSpace a.X) :
    CompactBody K :=
  letI := CompactPiece.boundaryCompact a.overBoundary hc
  ⟨b, (blue_embedding c).compactSpace, Orientation.pullOrientation (blue_regular c)
      (Orientation.boundary a.overBoundary w)⟩

end CornerFaces

def CornerCut.ofCut {w : CompactPiece (n+1)}
    {a b : Region (n+1)} {K : OpenManifold n} [CompactSpace K.X] {r l p : RegionOver K}
    (c : ProperCut a b w.region r l p)
    (left : c.left.rounding = Rounding.standard)
    (right : c.right.rounding = Rounding.standard) : CornerCut w :=
  letI : CompactSpace w.region.X := w.cell.compact
  let u := w.cell.orientation
  let v := Orientation.onLeft c u
  let y := Orientation.onRight c u
  have ac := c.closed_left.compactSpace
  have bc := c.closed_right.compactSpace
  { seam := CornerFaces.compactPiece c.left v ac
    L := .fromRegion a v ac
    R := .fromRegion b y bc
    leftExterior := CornerFaces.compactBody c.left v ac
    rightExterior := CornerFaces.compactBody c.right y bc
    cut := c
    leftBend := left
    rightBend := right
    extendsL := ⟨_, Orientation.positive_pullOrientation c.local_innerLeft u, c.map_innerLeft⟩
    extendsR := ⟨_, Orientation.positive_pullOrientation c.local_innerRight u, c.map_innerRight⟩
    leftSeamOrientation := Orientation.positive_pullOrientation (CornerFaces.red_regular c.left)
      (Orientation.boundary a.overBoundary v)
    rightSeamOrientation := by
      change Orientation.PreservesOrientation (Orientation.leftFace c u).neg
        (Orientation.boundary b.overBoundary y) _
      rw [← Orientation.opposite_properCut]
      exact Orientation.positive_pullOrientation (CornerFaces.red_regular c.right) _
    leftExteriorOrientation := Orientation.positive_pullOrientation (CornerFaces.blue_regular c.left) (Orientation.boundary a.overBoundary v)
    rightExteriorOrientation := Orientation.positive_pullOrientation (CornerFaces.blue_regular c.right) (Orientation.boundary b.overBoundary y) }

namespace CornerFaces

variable {a : Region (n+1)} {K : OpenManifold n} {r b : RegionOver K} [CompactSpace K.X]
variable (c : RoundedCorner a r b)

lemma red_tile (x : r.X) (t : Half) :
    c.corner.red.map (x, t) =
      (c.gluing.roundCorner c.rounding c.corner c.boundary.atlas c.smooth).collar.map
        (c.gluing.tile c.rounding (x, t)) :=
  (c.gluing.rounding_red c.rounding c.corner _).symm

lemma blue_tile (x : b.X) (t : Half) :
    c.corner.blue.map (x, t) =
      (c.gluing.roundCorner c.rounding c.corner c.boundary.atlas c.smooth).collar.map
        (c.gluing.swap.tile c.rounding.flip (x, t)) :=
  (c.gluing.rounding_blue c.rounding c.corner _).symm

lemma red_germ (h : c.rounding = Rounding.standard) (x : r.X)
    (hx : x ∉ range r.manifold.collar.boundary) :
    ∀ᶠ y in 𝓝 (x, (0 : Half)), c.roundedEquiv.homeomorph (c.corner.red.map y) =
      a.manifold.collar.map (leftFace c y.1, y.2) := by
  filter_upwards [TripleGluing.Prism.tileGerm (P := c.gluing) (.inl h) x hx,
    continuousAt_snd.eventually c.roundedEquiv.preservesGerm.map_collar_germ] with ⟨y, t⟩ tile map
  rw [red_tile, tile]
  exact map _

lemma blue_germ (h : c.rounding = Rounding.standard) (x : b.X)
    (hx : x ∉ range b.manifold.collar.boundary) :
    ∀ᶠ y in 𝓝 (x, (0 : Half)), c.roundedEquiv.homeomorph (c.corner.blue.map y) =
      a.manifold.collar.map (rightFace c y.1, y.2) := by
  filter_upwards [TripleGluing.Prism.tileGerm (P := c.gluing.swap)
      (.inr (congrArg Rounding.CornerMap.flip h)) x hx,
    continuousAt_snd.eventually c.roundedEquiv.preservesGerm.map_collar_germ] with ⟨y, t⟩ tile map
  rw [blue_tile, tile]
  exact map _

end CornerFaces

namespace CornerFaces

section Point
variable {A B C : OpenManifold n}

def PointPos {f : A.X → B.X} (l : A.atlas.LocalDiffeo B.atlas f) (v : Orientation.Field B) (x : A.X)
    (a : ModelOrientation A.atlas.E n) :=
  map (AtlasOrientation.derivativeEquiv (l x)) n a = v.field (f x)

lemma point_comp {f : A.X → B.X} (l : A.atlas.LocalDiffeo B.atlas f) {v : Orientation.Field B}
    {w : Orientation.Field C} {g : B.X → C.X} (h : Orientation.PreservesOrientation v w g) (x : A.X)
      (a : ModelOrientation A.atlas.E n)
    (s : PointPos l v x a) :
    PointPos (l.comp h.regular) w x a := by
  rw [PointPos, AtlasOrientation.derivativeEquiv_comp (l _) (h.regular _), ← map_trans, s]
  exact h.preserves _

lemma point_germ {f g : A.X → B.X} (l : A.atlas.LocalDiffeo B.atlas f)
    (r : A.atlas.LocalDiffeo B.atlas g) {v : Orientation.Field B} (x : A.X)
      (a : ModelOrientation A.atlas.E n)
    (s : PointPos l v x a) (h : f =ᶠ[𝓝 x] g) :
    PointPos r v x a := by
  have e : AtlasOrientation.derivativeEquiv (l x) = AtlasOrientation.derivativeEquiv (r x) := by
    apply DFunLike.ext; intro y
    exact DFunLike.congr_fun (h.mfderiv_eq (I := A.atlas.I) (I' := B.atlas.I)) y
  rw [PointPos, ← e, ← h.eq_of_nhds]
  exact s

end Point

lemma lift_point {A : OpenManifold n} (B : CompactPiece n)
    {f : A.X → B.bd.X} (l : A.atlas.LocalDiffeo B.bd.atlas f)
    (x : A.X) (t : OpenUnit) (a : ModelOrientation A.atlas.E n) :
    PointPos l B.outward x a ↔
      PointPos (A := A.prod openUnitInterval)
        ((l.prod unitIntervalAtlas.id_local).comp B.body.innerCollar_local) B.cell.orientation
        (x, t) (Orientation.extend A.atlas.dim a) := by
  rw [PointPos, PointPos, Orientation.boundary_iff B.cell.toRegionOver B.cell.orientation _ t,
    Orientation.extend_natural A.atlas.dim,
    AtlasOrientation.derivativeEquiv_comp (l.prod unitIntervalAtlas.id_local (x, t)) (B.body.innerCollar_local _),
    ← map_trans, Orientation.boundary_tangentMap_local (U := A) (V := B.bd)]
  rfl

end CornerFaces

lemma exists_small_height {p : Half → Prop} (h : ∀ᶠ t in 𝓝 0, p t) :
    ∃ t : OpenUnit, p (toHalf t) := by
  have hc : (0 : Half) ∈ closure (Subtype.val ⁻¹' OpenUnit) := by
    have sub : OpenUnit ⊆ range (Subtype.val : Half → ℝ) :=
      fun t ht => ⟨toHalf ⟨_, ht⟩, rfl⟩
    rw [closure_subtype, image_preimage_eq_of_subset sub, OpenUnit, closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨t, pt, ht⟩ := mem_closure_iff_nhds.mp hc _ h
  exact ⟨⟨t, ht⟩, pt⟩

lemma OrientedOnInterior.outward_square {a b : CompactPiece n} {f : a.X → b.X}
    (h : OrientedOnInterior a b f) {X : OpenManifold n} {w : Orientation.Field X}
    {i : X.X → a.bd.X} {j : X.X → b.bd.X}
    (hi : Orientation.PreservesOrientation w a.outward i)
    (hj : X.atlas.LocalDiffeo b.bd.atlas j)
    (square : ∀ x : X.X, ∀ᶠ p in 𝓝 (x, (0 : Half)),
      f (a.body.collar.map (i p.1, p.2)) = b.body.collar.map (j p.1, p.2)) :
    Orientation.PreservesOrientation w b.outward j := by
  obtain ⟨g, pos, comm⟩ := h
  refine ⟨hj, fun x => ?_⟩
  obtain ⟨t, ht⟩ := exists_small_height ((continuousAt_const (y := x) |>.prodMk_nhds
    continuousAt_id).eventually (square x).eventually_nhds)
  apply (CornerFaces.lift_point (A := X) b hj x t (w.field x)).mpr
  have s := (CornerFaces.lift_point (A := X) a hi.regular x t (w.field x)).mp (hi.preserves x)
  refine CornerFaces.point_germ _ _ _ _ (CornerFaces.point_comp _ pos _ _ s) ?_
  have ct : ContinuousAt (Prod.map id toHalf) (x, t) :=
    (continuous_id.prodMap (continuous_subtype_val.subtype_mk _)).continuousAt
  filter_upwards [ct.eventually ht] with ⟨y, z⟩ eq
  apply b.body.inner.open_emb.injective
  change b.body.inner.f (g (a.body.innerCollar (i y, z))) =
    b.body.inner.f (b.body.innerCollar (j y, z))
  rw [comm, a.body.map_innerCollar, b.body.map_innerCollar]
  exact eq

namespace CornerCut

variable {W : CompactPiece (n+1)} (s : CornerCut W)

/-- Seam-to-exterior square at all heights of the joined-cut coordinate, uniformly for small
boundary height. -/
lemma exterior_square :
    ∀ᶠ t : Half in 𝓝 0, ∀ x u,
      W.body.collar.map (s.cut.boundaryCollar (x, u), t) =
        s.cut.collar (s.seam.body.collar.map (x, t), u) :=
  s.cut.collar_product_germ

lemma edgeL_square (x : s.leftExterior.X) (hx : x ∉ range s.leftExterior.manifold.collar.boundary) :
    ∀ᶠ p in 𝓝 (x, (0 : Half)),
      s.cut.embedLeft (s.L.body.collar.map (CornerFaces.rightFace s.cut.left p.1, p.2)) =
        W.body.collar.map (s.edgeL p.1, p.2) := by
  filter_upwards [CornerFaces.blue_germ s.cut.left s.leftBend x hx,
    continuousAt_snd.eventually s.cut.gluedEquiv.preservesGerm.map_collar_germ] with ⟨y, t⟩ h map
  change _ = s.L.body.collar.map (CornerFaces.rightFace s.cut.left y, t) at h
  rw [← h, ProperCut.embedLeft, comp_apply, Homeomorph.symm_apply_apply, ProperCut.i, comp_apply,
    ← s.cut.gluing.collarMap_left]
  exact map _

lemma edgeL_pos :
    Orientation.PreservesOrientation s.leftExterior.orientation W.outward (s.edgeL ∘
        s.leftExterior.manifold.inner.f) := by
  apply s.extendsL.outward_square s.leftExteriorOrientation (s.cut.smooth_boundaryGluing.red.comp
    s.cut.gluedEquiv.boundaryMap.isLocalDiffeomorph)
  intro x
  exact ((s.leftExterior.manifold.inner.open_emb.continuous.prodMap continuous_id).continuousAt
      (x := (x, (0 : Half)))).eventually
    (s.edgeL_square _ (s.leftExterior.manifold.inner_not_boundary x))

lemma edgeR_square (x : s.rightExterior.X)
    (hx : x ∉ range s.rightExterior.manifold.collar.boundary) :
    ∀ᶠ p in 𝓝 (x, (0 : Half)),
      s.cut.embedRight (s.R.body.collar.map (CornerFaces.rightFace s.cut.right p.1, p.2)) =
        W.body.collar.map (s.edgeR p.1, p.2) := by
  filter_upwards [CornerFaces.blue_germ s.cut.right s.rightBend x hx,
    continuousAt_snd.eventually s.cut.gluedEquiv.preservesGerm.map_collar_germ] with ⟨y, t⟩ h map
  change _ = s.R.body.collar.map (CornerFaces.rightFace s.cut.right y, t) at h
  rw [← h, ProperCut.embedRight, comp_apply, Homeomorph.symm_apply_apply, ProperCut.j, comp_apply,
    ← s.cut.gluing.collarMap_right]
  exact map _

lemma edgeR_pos :
    Orientation.PreservesOrientation s.rightExterior.orientation W.outward (s.edgeR ∘
        s.rightExterior.manifold.inner.f) := by
  apply s.extendsR.outward_square s.rightExteriorOrientation (s.cut.smooth_boundaryGluing.blue.comp
    s.cut.gluedEquiv.boundaryMap.isLocalDiffeomorph)
  intro x
  exact ((s.rightExterior.manifold.inner.open_emb.continuous.prodMap continuous_id).continuousAt
      (x := (x, (0 : Half)))).eventually
    (s.edgeR_square _ (s.rightExterior.manifold.inner_not_boundary x))

end CornerCut

end

end OAI.Geometry.Manifold.Collars
