import OAI.Geometry.Manifold.Collars.CornerFaces
import OAI.Geometry.Skein.BoundaryAction.CollarFilter

/-!
The two pieces of a cut chamber embed into the rounded chamber with compatible collars.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

variable {n : ℕ}

namespace BoundaryCut

variable {K : OpenManifold n} {A B : RegionOver K} {X Y : OpenManifold (n+1)}
variable (s : CollarGluing A.manifold.collar B.manifold.collar X.X) (e : X.atlas.Diffeo Y.atlas)

def slit : CollarGluing A.manifold.collar B.manifold.collar Y.X where
  i := e ∘ s.i
  j := e ∘ s.j
  pushout := by
    refine ⟨e.toHomeomorph.isClosedEmbedding.comp s.pushout.closed_left,
      e.toHomeomorph.isClosedEmbedding.comp s.pushout.closed_right,
      fun x y => e.injective.eq_iff.trans (s.pushout.eq_iff x y), ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rcases s.pushout.onto x with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

lemma run : (slit s e).tube = e ∘ s.tube := by
  funext ⟨x, t⟩
  rw [comp_apply]
  rcases Band.pos_or_neg t with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rw [CollarGluing.tube_pos, CollarGluing.tube_pos]; rfl
  · rw [CollarGluing.tube_neg, CollarGluing.tube_neg]; rfl

lemma smooth_slit (h : s.Smooth X.atlas) : (slit s e).Smooth Y.atlas :=
  ⟨h.red.comp e.isLocalDiffeomorph, h.blue.comp e.isLocalDiffeomorph,
   by rw [run]; exact h.tube_local.comp e.isLocalDiffeomorph⟩

end BoundaryCut

def splitChamber {K : OpenManifold n} {A B : Manifold.Collars.OrientedBody K}
    {Y : Manifold.Collars.OrientedManifold (n+1)}
    (s : CollarGluing A.manifold.collar B.manifold.collar Y.X)
    (h : s.Smooth Y.atlas)
    (a : Manifold.Orientation.PreservesOrientation A.orientation Y.orientation
        (s.i ∘ A.manifold.inner.f))
    (b : Manifold.Orientation.PreservesOrientation B.orientation Y.orientation
        (s.j ∘ B.manifold.inner.f)) : Manifold.Collars.OrientedCut Y A B where
  toCollarGluing := s
  smoothCut := h
  left := ⟨_, a, s.pushout.closed_left.injective.comp A.manifold.inner.open_emb.injective⟩
  right := ⟨_, b, s.pushout.closed_right.injective.comp B.manifold.inner.open_emb.injective⟩
  viaLeft := rfl
  viaRight := rfl

variable {W : Manifold.Collars.CompactPiece (n+1)} (s : Manifold.Collars.CornerCut W)

def west :
    Manifold.Collars.OrientedCut s.L.toCollaredPiece.orientedBoundary
      s.leftExteriorPiece.toCollaredPiece.cell s.seam.toCollaredPiece.cell :=
  splitChamber (BoundaryCut.slit s.cut.left.gluing.swap s.cut.left.roundedEquiv.boundaryMap)
    (BoundaryCut.smooth_slit _ _ s.cut.left.smooth.flip) s.leftExteriorOrientation s.leftSeamOrientation

def east :
    Manifold.Collars.OrientedCut s.R.toCollaredPiece.orientedBoundary
      s.seam.toCollaredPiece.cell.neg s.rightExteriorPiece.toCollaredPiece.cell :=
  splitChamber (BoundaryCut.slit s.cut.right.gluing s.cut.right.roundedEquiv.boundaryMap)
    (BoundaryCut.smooth_slit _ _ s.cut.right.smooth) s.rightSeamOrientation s.rightExteriorOrientation

def outer :
    Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary
      s.leftExteriorPiece.toCollaredPiece.cell s.rightExteriorPiece.toCollaredPiece.cell :=
  splitChamber (BoundaryCut.slit (X := s.cut.gluing.boundaryManifold) s.cut.boundaryGluing
      s.cut.gluedEquiv.boundaryMap)
    (BoundaryCut.smooth_slit _ _ s.cut.smooth_boundaryGluing) s.edgeL_pos s.edgeR_pos

lemma west_run : (west s).tube =
    s.cut.left.roundedEquiv.boundaryMap ∘ s.cut.left.gluing.swap.tube :=
  BoundaryCut.run _ _

lemma east_run : (east s).tube =
    s.cut.right.roundedEquiv.boundaryMap ∘ s.cut.right.gluing.tube :=
  BoundaryCut.run _ _

lemma outer_run : (outer s).tube = s.cut.boundaryCollar :=
  BoundaryCut.run _ _

def interiorEmbedding {M N : Manifold.Collars.CompactPiece n} {f : M.X → N.X}
    (h : Manifold.Collars.OrientedOnInterior M N f) (i : Injective f)
    (g : M.toCollaredPiece.inside.X → N.toCollaredPiece.inside.X)
    (c : ∀ x, N.toCollaredPiece.interiorInclusion (g x) =
        f (M.toCollaredPiece.interiorInclusion x)) :
    Manifold.Collars.OrientedEmbedding M.toCollaredPiece.inside N.toCollaredPiece.inside where
  f := g
  preservesOrientation := by
    obtain ⟨g', p, h⟩ := h
    exact (show g' = g from funext fun x =>
      N.body.inner.open_emb.injective ((h x).trans (c x).symm)) ▸ p
  inj := fun x y h => M.body.inner.open_emb.injective (i <|
    (c x).symm.trans <| h ▸ c y)

def leftEmbedding :
    Manifold.Collars.OrientedEmbedding s.L.toCollaredPiece.inside W.toCollaredPiece.inside :=
  interiorEmbedding s.extendsL s.cut.closed_left.injective _ s.cut.map_innerLeft

def rightEmbedding :
    Manifold.Collars.OrientedEmbedding s.R.toCollaredPiece.inside W.toCollaredPiece.inside :=
  interiorEmbedding s.extendsR s.cut.closed_right.injective _ s.cut.map_innerRight

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Skein.BoundaryAction Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

variable {n : ℕ}

section Signs

variable (i : Bool)

/-- Coordinates directed to side i, to global through coordinate. -/
def orientBand : Band → Band := if i then id else Band.reflect

lemma sign_local : bandAtlas.LocalDiffeo bandAtlas (orientBand i) := by
  cases i
  · exact reflection.isLocalDiffeomorph
  · exact bandAtlas.id_local

lemma sign_comp (t) : orientBand i (orientBand i t) = t := by
  cases i
  · exact Band.reflect.left_inv t
  · rfl

lemma sign_zero : orientBand i 0 = 0 := by
  cases i
  · exact Subtype.ext (neg_zero)
  · rfl

lemma sign_abs (t) : |(orientBand i t).val| = |t.val| := by
  cases i
  · exact abs_neg _
  · rfl

def depth (t : OpenUnit) := orientBand i (posBand t)

lemma depth_local : unitIntervalAtlas.LocalDiffeo bandAtlas (depth i) :=
  localDiffeo_posBand.comp (sign_local i)

lemma depth_abs (t : OpenUnit) : |(depth i t).val| = t.val := by
  rw [depth, sign_abs]
  exact abs_of_pos t.2.1

lemma depth_ne (t : OpenUnit) : depth i t ≠ 0 := by
  intro h
  have e := depth_abs i t
  rw [h] at e
  exact t.2.1.ne (by simpa only [show (0 : Band).val = 0 from rfl, abs_zero] using e)

lemma depth_span (t : Band) (h : t ≠ 0) : ∃ j u, depth j u = t := by
  rcases Band.pos_or_neg t with ⟨s,rfl⟩|⟨s,rfl⟩
  · have hs : s ≠ 0 := by intro hs; rw [hs] at h; exact h rfl
    obtain ⟨u, rfl⟩ := Band.exists_toHalf hs
    exact ⟨true, u, rfl⟩
  · have hs : s ≠ 0 := by intro hs; rw [hs,Band.neg_zero] at h; exact h rfl
    obtain ⟨u, rfl⟩ := Band.exists_toHalf hs
    exact ⟨false, u, rfl⟩

end Signs

variable {W : Manifold.Collars.CompactPiece (n+1)} (s : Manifold.Collars.CornerCut W)

abbrev piece : Bool → Manifold.Collars.CompactPiece (n+1)
| false => s.L
| true => s.R

abbrev outerFace : Bool → Manifold.Collars.CompactBody s.seam.bd
| false => s.leftExterior
| true => s.rightExterior

abbrev outerPiece (i : Bool) : Manifold.Collars.CompactPiece n where
  bd := s.seam.bd
  cell := outerFace s i

/-- Open sides. -/
def pieceInclusion (i : Bool) :
    Manifold.Collars.OrientedEmbedding (piece s i).toCollaredPiece.inside
      W.toCollaredPiece.inside :=
  match i with
  | false => leftEmbedding s
  | true => rightEmbedding s

def collar := s.cut.collarInterior

def centralSlice (x : s.seam.toCollaredPiece.inside.X) := collar s (x, 0)

lemma collar_local :
    (s.seam.toCollaredPiece.inside.atlas.prod bandAtlas).LocalDiffeo W.toCollaredPiece.inside.atlas
    (collar s) := s.cut.collarInterior_local

lemma collar_full (x : s.seam.toCollaredPiece.inside.X) (t) :
    W.toCollaredPiece.interiorInclusion (collar s (x, t)) =
      s.cut.collar (s.seam.toCollaredPiece.interiorInclusion x, t) := s.cut.map_collarInterior x t

lemma collar_inj : Injective (collar s) := by
  rintro ⟨x, t⟩ ⟨y, u⟩ h
  have e := congr_arg W.toCollaredPiece.interiorInclusion h
  rw [collar_full, collar_full] at e
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj (s.cut.isOpenEmbedding_collar.injective e)
  exact Prod.ext (s.seam.body.inner.open_emb.injective e₁) rfl

def side : (i : Bool) → (piece s i).X → W.X
| false => s.cut.embedLeft
| true => s.cut.embedRight

lemma pieceInclusion_full (i : Bool) (x) :
    W.toCollaredPiece.interiorInclusion ((pieceInclusion s i).f x) =
      side s i ((piece s i).toCollaredPiece.interiorInclusion x) := by
  cases i
  · exact s.cut.map_innerLeft x
  · exact s.cut.map_innerRight x

lemma pieceInclusion_range (i : Bool) (x : W.toCollaredPiece.inside.X) :
    x ∈ range (pieceInclusion s i).f ↔ W.toCollaredPiece.interiorInclusion x ∉
      range (side s (!i)) := by
  have split : W.toCollaredPiece.interiorInclusion x ∈ range (side s i) ∨
      W.toCollaredPiece.interiorInclusion x ∈ range (side s (!i)) := by
    cases i
    · exact s.cut.cover _
    · exact (s.cut.cover _).symm
  have test (y : (piece s i).X) :
      y ∈ range (piece s i).toCollaredPiece.interiorInclusion ↔
        side s i y ∈ range W.toCollaredPiece.interiorInclusion ∧ side s i y ∉ range (side s (!i)) := by
    cases i
    · exact s.cut.left_mem_inner _
    · exact s.cut.right_mem_inner _
  constructor
  · rintro ⟨x, rfl⟩
    rw [pieceInclusion_full]
    exact ((test _).mp (mem_range_self x)).2
  intro h
  obtain ⟨y, hy⟩ := split.resolve_right h
  have mem : y ∈ range (piece s i).toCollaredPiece.interiorInclusion :=
    (test y).mpr (by rw [hy]; exact ⟨mem_range_self _, h⟩)
  obtain ⟨z, rfl⟩ := mem
  exact ⟨z, W.body.inner.open_emb.injective ((pieceInclusion_full s _ _).trans hy)⟩

lemma centralSlice_inter (x : W.toCollaredPiece.inside.X) :
    x ∈ range (centralSlice s) ↔
      W.toCollaredPiece.interiorInclusion x ∈ range (side s false) ∩ range (side s true) := by
  rw [show range (side s false) ∩ range (side s true) = _ from s.cut.intersection]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (collar_full s _ _).symm⟩
  rintro ⟨y, hy⟩
  change s.cut.collar (y, 0) = W.toCollaredPiece.interiorInclusion x at hy
  have mem : y ∈ range s.seam.toCollaredPiece.interiorInclusion := by
    change y ∈ range s.seam.body.inner.f
    rw [s.seam.body.mem_inner_iff, ← s.cut.collar_mem_boundary y 0, hy]
    exact W.body.inner_not_boundary x
  obtain ⟨z, rfl⟩ := mem
  exact ⟨z, W.body.inner.open_emb.injective ((collar_full s _ _).trans hy)⟩

lemma pieceInclusion_apart (i : Bool) (x) :
    (pieceInclusion s i).f x ∉ range (pieceInclusion s (!i)).f := by
  rw [pieceInclusion_range, not_not, Bool.not_not, pieceInclusion_full]
  exact mem_range_self _

lemma pieceInclusion_not_centralSlice (i : Bool) (x) :
    (pieceInclusion s i).f x ∉ range (centralSlice s) := by
  rw [centralSlice_inter]
  have h := (pieceInclusion_range s i _).mp (mem_range_self x)
  cases i
  · exact fun h' => h h'.2
  · exact fun h' => h h'.1

lemma centralSlice_not_pieceInclusion (x) (i : Bool) :
    centralSlice s x ∉ range (pieceInclusion s i).f :=
  fun ⟨y, hy⟩ => pieceInclusion_not_centralSlice s i y ⟨_, hy.symm⟩

lemma centralSlice_iff (x) : x ∈ range (centralSlice s) ↔
    x ∉ range (pieceInclusion s false).f ∧ x ∉ range (pieceInclusion s true).f := by
  rw [pieceInclusion_range, pieceInclusion_range, not_not, not_not, centralSlice_inter]
  exact and_comm

lemma pieceInclusion_cover (x) (h : x ∉ range (centralSlice s)) :
    x ∈ range (pieceInclusion s false).f ∨ x ∈ range (pieceInclusion s true).f := by
  by_contra! k
  exact h ((centralSlice_iff s _).mpr k)

lemma pieceInclusion_of_mem (i : Bool) (x)
    (h : W.toCollaredPiece.interiorInclusion x ∈ range (side s i))
    (k : x ∉ range (centralSlice s)) : x ∈ range (pieceInclusion s i).f := by
  rw [pieceInclusion_range]
  rw [centralSlice_inter] at k
  cases i
  · exact fun t => k ⟨h, t⟩
  · exact fun t => k ⟨t, h⟩

abbrev corner : (i : Bool) → RoundedCorner (piece s i).region
    s.seam.cell.toRegionOver (outerPiece s i).cell.toRegionOver
| false => s.cut.left
| true => s.cut.right

lemma corner_pattern (i : Bool) : (corner s i).rounding = Rounding.standard := by
  cases i
  · exact s.leftBend
  · exact s.rightBend

lemma side_corner (i : Bool) (x : s.seam.toCollaredPiece.inside.X) (u : OpenUnit) :
    side s i ((corner s i).roundedEquiv.homeomorph
      ((corner s i).corner.red.map (s.seam.toCollaredPiece.interiorInclusion x, toHalf u))) =
      W.toCollaredPiece.interiorInclusion (collar s (x, depth i u)) := by
  rw [collar_full]
  cases i
  · exact (s.cut.embedLeft_apply _).trans (s.cut.sides.tube_neg _ _).symm
  · exact (s.cut.embedRight_apply _).trans (s.cut.sides.tube_pos _ _).symm

lemma collar_centralSlice (x) (t) : collar s (x, t) ∈ range (centralSlice s) ↔ t = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    exact (Prod.mk.inj (collar_inj s hy)).2.symm
  · rintro rfl; exact ⟨x, rfl⟩

lemma collar_pieceInclusion (x) (i : Bool) (u : OpenUnit) :
    collar s (x, depth i u) ∈ range (pieceInclusion s i).f :=
  pieceInclusion_of_mem s i _ ⟨_, side_corner s i x u⟩
    (by rw [collar_centralSlice]; exact depth_ne i u)

lemma collar_pieceInclusion_iff (x) (t) (i : Bool) :
    collar s (x, t) ∈ range (pieceInclusion s i).f ↔ ∃ u, t = depth i u := by
  constructor
  · rintro ⟨y, hy⟩
    have ht := pieceInclusion_not_centralSlice s i y
    rw [hy, collar_centralSlice] at ht
    obtain ⟨j, u, rfl⟩ := depth_span t ht
    have e : j = i := by
      by_contra k
      have k' : j = !i := by cases j <;> cases i <;> simp_all only [not_true_eq_false] <;> rfl
      apply pieceInclusion_apart s i y
      rw [hy, ← k']
      exact collar_pieceInclusion s x j u
    rw [e]
    exact ⟨_, rfl⟩
  · rintro ⟨u, rfl⟩
    exact collar_pieceInclusion s x i u

/-! Piece boundary slit with global through orientation. -/

def seamInclusion (i : Bool) : s.seam.toCollaredPiece.inside.X → (piece s i).bd.X :=
  Manifold.Collars.CornerFaces.leftFace (corner s i) ∘ s.seam.toCollaredPiece.interiorInclusion

def outerInclusion (i : Bool) : (outerPiece s i).toCollaredPiece.inside.X → (piece s i).bd.X :=
  Manifold.Collars.CornerFaces.rightFace (corner s i) ∘
    (outerPiece s i).toCollaredPiece.interiorInclusion

def boundaryInclusion : (i : Bool) → (outerPiece s i).toCollaredPiece.inside.X → W.bd.X
| false => (outer s).left.f
| true => (outer s).right.f

def through : (i : Bool) → s.seam.bd.X × Band → (piece s i).bd.X
| false => (west s).tube
| true => (east s).tube

lemma seamInclusion_local (i : Bool) :
    s.seam.toCollaredPiece.inside.atlas.LocalDiffeo (piece s i).bd.atlas (seamInclusion s i) :=
  Manifold.Collars.CornerFaces.red_regular (corner s i)

lemma outerInclusion_local (i : Bool) :
    (outerPiece s i).toCollaredPiece.inside.atlas.LocalDiffeo (piece s i).bd.atlas
      (outerInclusion s i) :=
  Manifold.Collars.CornerFaces.blue_regular (corner s i)

lemma boundaryInclusion_local (i : Bool) :
    (outerPiece s i).toCollaredPiece.inside.atlas.LocalDiffeo W.bd.atlas
      (boundaryInclusion s i) := by
  cases i
  · exact (outer s).left.preservesOrientation.regular
  · exact (outer s).right.preservesOrientation.regular

lemma through_local (i : Bool) :
    (s.seam.bd.atlas.prod bandAtlas).LocalDiffeo (piece s i).bd.atlas (through s i) := by
  cases i
  · exact (west s).smoothCut.tube_local
  · exact (east s).smoothCut.tube_local

lemma through_corner (i : Bool) (x : s.seam.bd.X) (t : Band) :
    through s i (x, orientBand i t) =
      (corner s i).roundedEquiv.boundaryMap ((corner s i).gluing.tube (x, t)) := by
  cases i
  · rw [through, west_run, comp_apply]
    exact congrArg s.cut.left.roundedEquiv.boundaryMap (s.cut.left.gluing.tube_swap_reflect x t)
  · rw [through, east_run]; rfl

/-! Exact squares at open faces, locally for small positive depth. -/

lemma include_rise (A : Manifold.Collars.CompactPiece n) (x : A.bd.X) (u : OpenUnit) :
    A.toCollaredPiece.interiorInclusion (A.body.innerCollar (x, u)) =
      A.body.collar.map (x, toHalf u) := A.body.map_innerCollar _

lemma include_inj (A : Manifold.Collars.CompactPiece n) :
    Injective A.toCollaredPiece.interiorInclusion :=
  A.body.inner.open_emb.injective

lemma seamInclusion_square (i : Bool) (x : s.seam.toCollaredPiece.inside.X) :
    ∀ᶠ z in 𝓝 x ×ˢ inwardGerm,
      (pieceInclusion s i).f ((piece s i).body.innerCollar (seamInclusion s i z.1, z.2)) =
        collar s (z.1, depth i z.2) := by
  have tin : Tendsto (Prod.map s.seam.toCollaredPiece.interiorInclusion toHalf) (𝓝 x ×ˢ inwardGerm)
      (𝓝 (s.seam.toCollaredPiece.interiorInclusion x, (0 : Half))) :=
    (s.seam.body.inner.open_emb.continuous.continuousAt.tendsto.comp tendsto_fst).prodMk_nhds
      (inwardGerm_Hjoin.comp tendsto_snd)
  filter_upwards [tin.eventually
    (Manifold.Collars.CornerFaces.red_germ (corner s i) (corner_pattern s i) _ (s.seam.body.inner_not_boundary x))]
    with ⟨y, t⟩ hy
  change _ = (piece s i).body.collar.map (seamInclusion s i y, toHalf t) at hy
  apply include_inj W
  rw [pieceInclusion_full, include_rise, ← hy]
  exact side_corner s i y t

lemma outerInclusion_square (i : Bool) (x : (outerPiece s i).toCollaredPiece.inside.X) :
    ∀ᶠ z in 𝓝 x ×ˢ inwardGerm,
      (pieceInclusion s i).f ((piece s i).body.innerCollar (outerInclusion s i z.1, z.2)) =
        W.body.innerCollar (boundaryInclusion s i z.1, z.2) := by
  have tin :
      Tendsto (Prod.map (outerPiece s i).toCollaredPiece.interiorInclusion toHalf)
        (𝓝 x ×ˢ inwardGerm)
      (𝓝 ((outerPiece s i).toCollaredPiece.interiorInclusion x, (0 : Half))) :=
    ((outerPiece s i).body.inner.open_emb.continuous.continuousAt.tendsto.comp tendsto_fst).prodMk_nhds
      (inwardGerm_Hjoin.comp tendsto_snd)
  suffices hf : ∀ᶠ z in 𝓝 x ×ˢ inwardGerm,
      side s i ((piece s i).body.collar.map (outerInclusion s i z.1, toHalf z.2)) =
        W.body.collar.map (boundaryInclusion s i z.1, toHalf z.2) by
    filter_upwards [hf] with z hz
    apply include_inj W
    rw [pieceInclusion_full, include_rise, include_rise, hz]
  cases i
  · exact tin.eventually (s.edgeL_square _ ((outerPiece s false).body.inner_not_boundary x))
  · exact tin.eventually (s.edgeR_square _ ((outerPiece s true).body.inner_not_boundary x))

lemma outer_square :
    ∀ᶠ y in inwardGerm, ∀ x t,
      collar s (s.seam.body.innerCollar (x, y), t) = W.body.innerCollar ((outer s).tube (x, t),
          y) := by
  filter_upwards [inwardGerm_Hjoin.eventually s.exterior_square] with y e x t
  apply include_inj W
  rw [collar_full, include_rise, include_rise, outer_run, e]

/-! Corner model in interior coordinates. -/

abbrev unround := Rounding.standard.inner.symm

abbrev roundCorner := Rounding.standard.inner

abbrev quadrantFilter : Filter Rounding.OpenSquare := inwardGerm ×ˢ inwardGerm

abbrev halfStripFilter : Filter Rounding.OpenRect := 𝓝 0 ×ˢ inwardGerm

lemma tendsto_inwardGerm_of_half {X : Type} {F : Filter X} {f : X → OpenUnit}
    (h : Tendsto (toHalf ∘ f) F (𝓝 0)) : Tendsto f F inwardGerm :=
  tendsto_inwardGerm_iff.mpr (continuous_subtype_val.continuousAt.tendsto.comp h)

lemma form_filter : Tendsto roundCorner quadrantFilter halfStripFilter := by
  have h : Tendsto (Rounding.includeRect ∘ roundCorner) quadrantFilter (𝓝 (0, 0)) := by
    rw [show Rounding.includeRect ∘ roundCorner = Rounding.standard.map ∘
        Rounding.includeSquare from
      funext Rounding.standard.map_inner,
      show ((0, 0) : Rounding.Rect) = Rounding.standard.map (0, 0) from
        (Rounding.standard.map_blue 0).symm]
    exact Rounding.standard.map.continuous.continuousAt.tendsto.comp
      ((inwardGerm_Hjoin.comp tendsto_fst).prodMk_nhds (inwardGerm_Hjoin.comp tendsto_snd))
  exact h.fst_nhds.prodMk (tendsto_inwardGerm_of_half (f := fun z => (roundCorner z).2) h.snd_nhds)

lemma unround_filter : Tendsto unround halfStripFilter quadrantFilter := by
  have h : Tendsto (Rounding.includeSquare ∘ unround) halfStripFilter (𝓝 (0, 0)) := by
    have e : ((0, 0) : Rounding.Square) = Rounding.standard.map.symm (0, 0) := by
      apply Rounding.standard.map.injective
      rw [Homeomorph.apply_symm_apply]
      exact Rounding.standard.map_blue 0
    rw [show Rounding.includeSquare ∘ unround = Rounding.standard.map.symm ∘
        Rounding.includeRect from
      funext Rounding.standard.map_inner_symm, e]
    exact Rounding.standard.map.symm.continuous.continuousAt.tendsto.comp
      (tendsto_fst.prodMk_nhds (inwardGerm_Hjoin.comp tendsto_snd))
  exact (tendsto_inwardGerm_of_half (f := fun z => (unround z).1) h.fst_nhds).prodMk
    (tendsto_inwardGerm_of_half (f := fun z => (unround z).2) h.snd_nhds)

/-- Exact formula in rounded neck coordinates near joint. -/
lemma form_square (i : Bool) :
    ∀ᶠ q in quadrantFilter, ∀ x,
      (pieceInclusion s i).f ((piece s i).body.innerCollar
        (through s i (x, orientBand i (roundCorner q).1), (roundCorner q).2)) =
      collar s (s.seam.body.innerCollar (x, q.1), depth i q.2) := by
  filter_upwards [(inwardGerm_Hjoin.comp form_filter.snd).eventually
    (corner s i).roundedEquiv.preservesGerm.map_collar_germ] with q h x
  apply include_inj W
  rw [pieceInclusion_full, include_rise, through_corner, ← side_corner]
  congr 1
  rw [include_rise, Manifold.Collars.CornerFaces.red_tile]
  have tile :
      (corner s i).gluing.tile (corner s i).rounding
        (s.seam.body.collar.map (x, toHalf q.1), toHalf q.2) =
      ((corner s i).gluing.tube (x, (roundCorner q).1), toHalf (roundCorner q).2) := by
    have e : Rounding.standard.map (toHalf q.1, toHalf q.2) =
        ((roundCorner q).1, toHalf (roundCorner q).2) := (Rounding.standard.map_inner q).symm
    rw [corner_pattern, CollarGluing.tile_collar, e]
  rw [tile]
  exact (h _).symm

lemma unround_square (i : Bool) :
    ∀ᶠ q in halfStripFilter, ∀ x,
      (pieceInclusion s i).f ((piece s i).body.innerCollar
        (through s i (x, orientBand i q.1), q.2)) =
      collar s (s.seam.body.innerCollar (x, (unround q).1), depth i (unround q).2) := by
  filter_upwards [unround_filter.eventually (form_square s i)] with q h x
  have e := h x
  rw [show roundCorner (unround q) = q from Rounding.standard.inner.apply_symm_apply _] at e
  exact e

lemma collar_slab_closed {T : Set Band} (hT : IsCompact T) :
    IsClosed (collar s '' (univ ×ˢ T)) := by
  have e : collar s '' (univ ×ˢ T) =
      W.toCollaredPiece.interiorInclusion ⁻¹' (s.cut.collar '' (univ ×ˢ T)) := by
    ext z; constructor
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      exact ⟨_, ⟨trivial, ht.2⟩, (collar_full s x t).symm⟩
    · rintro ⟨⟨x, t⟩, ht, hx⟩
      have h : x ∈ range s.seam.body.inner.f := by
        rw [s.seam.body.mem_inner_iff, ← s.cut.collar_mem_boundary x t, hx]
        exact W.body.inner_not_boundary z
      obtain ⟨x, rfl⟩ := h
      exact ⟨⟨x, t⟩, ⟨trivial, ht.2⟩, include_inj W ((collar_full s _ _).trans hx)⟩
  rw [e]
  exact ((isCompact_univ.prod hT).image s.cut.isOpenEmbedding_collar.continuous).isClosed.preimage
    W.body.inner.open_emb.continuous

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere
