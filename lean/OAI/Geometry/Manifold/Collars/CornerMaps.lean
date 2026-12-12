import OAI.Geometry.Manifold.CylinderOrientations
import OAI.Geometry.Manifold.Gluing.CylinderInsertion

/-!
Compatible maps on both sides of a corner descend through rounding.
-/

/-! ## Collar-strict maps of bodies (unoriented) -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting
open Set Function Filter _root_.Topology

variable {n : ℕ}
variable {a b c : OpenManifold n}
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Local diffeo of bodies carrying collar strictly. If part of a disjoint-union split,
automatically a closed embedding. -/
structure BodyMap (A : CollaredManifold X a) (B : CollaredManifold Y b) where
  point : X → Y
  edge : a.X → b.X
  inside : A.inner.domain.X → B.inner.domain.X
  localDiffeo : a.atlas.LocalDiffeo b.atlas edge
  regular : A.inner.domain.atlas.LocalDiffeo B.inner.domain.atlas inside
  collar : ∀ x t, point (A.collar.map (x, t)) = B.collar.map (edge x, t)
  formula : ∀ x, B.inner.f (inside x) = point (A.inner.f x)

namespace BodyMap
variable {A : CollaredManifold X a} {B : CollaredManifold Y b} {C : CollaredManifold Z c}
variable (g : BodyMap A B)

lemma map_boundary (x) :
    g.point (A.collar.boundary x) = B.collar.boundary (g.edge x) := g.collar _ 0

lemma map_innerCollar (x) (t : OpenUnit) :
    g.inside (A.innerCollar (x, t)) = B.innerCollar (g.edge x, t) := by
  apply B.inner.open_emb.injective
  rw [g.formula, A.map_innerCollar, B.map_innerCollar]
  exact g.collar ..

def idMap (A : CollaredManifold X a) : BodyMap A A :=
  ⟨id, id, id, a.atlas.id_local, A.inner.domain.atlas.id_local, fun _ _ => rfl, fun _ => rfl⟩

def trans (h : BodyMap B C) : BodyMap A C where
  point := h.point ∘ g.point
  edge := h.edge ∘ g.edge
  inside := h.inside ∘ g.inside
  localDiffeo := SmoothStructure.LocalDiffeo.comp g.localDiffeo h.localDiffeo
  regular := SmoothStructure.LocalDiffeo.comp g.regular h.regular
  collar x t := by simp only [comp_apply, g.collar, h.collar]
  formula x := by simp only [comp_apply, h.formula, g.formula]

def suit {e} {f} (h : A.PreservesCollar B e f) : BodyMap A B where
  point := f
  edge := e
  inside := h.exists_innerDiffeo.choose
  localDiffeo := e.isLocalDiffeomorph
  regular := h.exists_innerDiffeo.choose.isLocalDiffeomorph
  collar := h.map_collar
  formula := h.exists_innerDiffeo.choose_spec

def inl (A : CollaredManifold X a) (B : CollaredManifold Y b) : BodyMap A (A.sum B) :=
  ⟨Sum.inl, Sum.inl, Sum.inl, SmoothStructure.localDiffeo_inl _ _,
      SmoothStructure.localDiffeo_inl _ _, fun _ _ => rfl, fun _ => rfl⟩

def inr (A : CollaredManifold X a) (B : CollaredManifold Y b) : BodyMap B (A.sum B) :=
  ⟨Sum.inr, Sum.inr, Sum.inr, SmoothStructure.localDiffeo_inr _ _,
      SmoothStructure.localDiffeo_inr _ _, fun _ _ => rfl, fun _ => rfl⟩

lemma nhds (x) : map g.point (𝓝 x) = 𝓝 (g.point x) := by
  by_cases h : x ∈ range A.collar.boundary
  · obtain ⟨x, rfl⟩ := h
    change map g.point (𝓝 (A.collar.map (x, 0))) = _
    rw [g.map_boundary, ← A.collar.emb.map_nhds_eq, map_map,
      show g.point ∘ A.collar.map = B.collar.map ∘ Prod.map g.edge id from
        funext fun _ => g.collar ..,
      ← map_map,
      (g.localDiffeo.isOpenMap.prodMap .id).map_nhds_eq
        (g.localDiffeo.contMDiff.continuous.prodMap continuous_id).continuousAt,
      B.collar.emb.map_nhds_eq]
    rfl
  · obtain ⟨x, rfl⟩ := (A.mem_inner_iff _).mpr h
    rw [← g.formula, ← A.inner.open_emb.map_nhds_eq, map_map,
      ← show B.inner.f ∘ g.inside = g.point ∘ A.inner.f from funext g.formula,
      ← map_map,
      g.regular.isOpenMap.map_nhds_eq g.regular.contMDiff.continuous.continuousAt,
      B.inner.open_emb.map_nhds_eq]

lemma continuous : Continuous g.point :=
  continuous_iff_continuousAt.mpr fun x => (g.nhds x).le

lemma openMap : IsOpenMap g.point :=
  isOpenMap_iff_nhds_le.mpr fun x => (g.nhds x).ge

lemma positive_edge {A : RegionOver a} {B : RegionOver b} (g : BodyMap A.manifold B.manifold)
    {u v} (h : Orientation.PreservesOrientation u v g.inside) : Orientation.PreservesOrientation
      (Orientation.boundary A u) (Orientation.boundary B v) g.edge :=
  Orientation.positive_of fun x => Orientation.positiveAt_boundary A B (t := ⟨1/2, by constructor <;> norm_num⟩)
    (g.localDiffeo x) (h.pointwise _) (Eventually.of_forall fun y => g.map_innerCollar ..)

lemma positive_inside {M N : CompactPiece n} (g : BodyMap M.body N.body)
    (h : OrientedOnInterior M N g.point) : Orientation.PreservesOrientation M.cell.orientation
      N.cell.orientation g.inside := by
  obtain ⟨p, hp, e⟩ := h
  have : g.inside = p := funext fun x => N.body.inner.open_emb.injective
    ((g.formula x).trans (e x).symm)
  rwa [this]

end BodyMap

structure BodyWithBoundary (n : ℕ) where
  bd : OpenManifold n
  X : Type
  [top : TopologicalSpace X]
  body : CollaredManifold X bd
attribute [instance] BodyWithBoundary.top

abbrev bodyWithBoundary (A : CollaredManifold X a) : BodyWithBoundary n := ⟨_, _, A⟩

structure BodyDecomposition (ι : Type) (A : CollaredManifold X a) where
  part : ι → BodyWithBoundary n
  item (i : ι) : BodyMap (part i).body A
  union : Bijective (fun p : Σ i, (part i).X => (item p.1).point p.2)

namespace BodyDecomposition
variable {A : CollaredManifold X a} {B : CollaredManifold Y b} {ι κ : Type}

def one (A : CollaredManifold X a) : BodyDecomposition Unit A where
  part _ := bodyWithBoundary A
  item _ := .idMap A
  union := ⟨by rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩ h; cases h; rfl,
    fun x => ⟨⟨(), x⟩, rfl⟩⟩

def plus (f : BodyDecomposition ι A) (g : BodyDecomposition κ B) :
    BodyDecomposition (ι ⊕ κ) (A.sum B) where
  part := Sum.elim f.part g.part
  item := Sum.rec (fun i => (f.item i).trans (.inl A B)) (fun i => (g.item i).trans (.inr A B))
  union := by
    let e := Equiv.sumSigmaDistrib (fun i => (Sum.elim f.part g.part i).X)
    convert (f.union.sumMap g.union).comp e.bijective using 1
    funext ⟨i, x⟩; cases i <;> rfl

variable (f : BodyDecomposition ι A)

def reindex (e : κ ≃ ι) : BodyDecomposition κ A where
  part i := f.part (e i)
  item i := f.item (e i)
  union := f.union.comp (Equiv.sigmaCongrLeft e).bijective

def homeo : (Σ i, (f.part i).X) ≃ₜ X :=
  (Equiv.ofBijective _ f.union).toHomeomorphOfContinuousOpen
    (continuous_sigma_iff.mpr fun i => (f.item i).continuous)
    (isOpenMap_sigma.mpr fun i => (f.item i).openMap)

lemma embedding (i) : IsClosedEmbedding (f.item i).point :=
  f.homeo.isClosedEmbedding.comp .sigmaMk

lemma mem_boundary_iff (i) (x) :
    (f.item i).point x ∈ range A.collar.boundary ↔ x ∈ range (f.part i).body.collar.boundary := by
  constructor
  · intro h
    by_contra k
    obtain ⟨u, rfl⟩ := ((f.part i).body.mem_inner_iff _).mpr k
    exact ((A.mem_inner_iff _).mp ⟨_, (f.item i).formula u⟩) h
  · rintro ⟨x, rfl⟩
    exact ⟨_, ((f.item i).map_boundary x).symm⟩

lemma edge_union :
    Bijective (fun p : Σ i, (f.part i).bd.X => (f.item p.1).edge p.2) := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have E := f.union.1 (a₁ := ⟨i, _⟩) (a₂ := ⟨j, _⟩)
      (((f.item i).map_boundary x).trans ((congrArg A.collar.boundary h).trans ((f.item j).map_boundary y).symm))
    obtain rfl := congrArg Sigma.fst E
    exact congrArg (Sigma.mk i) ((f.part i).body.collar.isClosedEmbedding_boundary.injective
        (by injection E))
  · intro x
    obtain ⟨⟨i, y⟩, e⟩ := f.union.2 (A.collar.boundary x)
    obtain ⟨z, rfl⟩ := (f.mem_boundary_iff i y).mp ⟨x, e.symm⟩
    exact ⟨⟨i, z⟩, A.collar.isClosedEmbedding_boundary.injective
        (((f.item i).map_boundary z).symm.trans e)⟩

def edge_homeo : (Σ i, (f.part i).bd.X) ≃ₜ a.X :=
  (Equiv.ofBijective _ f.edge_union).toHomeomorphOfContinuousOpen
    (continuous_sigma_iff.mpr fun i => (f.item i).localDiffeo.contMDiff.continuous)
    (isOpenMap_sigma.mpr fun i => (f.item i).localDiffeo.isOpenMap)

lemma edge_embedding (i) : IsClosedEmbedding (f.item i).edge :=
  f.edge_homeo.isClosedEmbedding.comp .sigmaMk

lemma inside_union :
    Bijective (fun p : Σ i, (f.part i).body.inner.domain.X => (f.item p.1).inside p.2) := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have E := f.union.1 (a₁ := ⟨i, _⟩) (a₂ := ⟨j, _⟩)
      (((f.item i).formula x).symm.trans ((congrArg A.inner.f h).trans ((f.item j).formula y)))
    obtain rfl := congrArg Sigma.fst E
    exact congrArg (Sigma.mk i) ((f.part i).body.inner.open_emb.injective (by injection E))
  · intro x
    obtain ⟨⟨i, y⟩, e⟩ := f.union.2 (A.inner.f x)
    obtain ⟨z, rfl⟩ := ((f.part i).body.mem_inner_iff y).mpr
      ((f.mem_boundary_iff i y).not.mp ((A.mem_inner_iff _).mp ⟨x, e.symm⟩))
    exact ⟨⟨i, z⟩, A.inner.open_emb.injective (((f.item i).formula z).trans e)⟩

def inside_homeo : (Σ i, (f.part i).body.inner.domain.X) ≃ₜ A.inner.domain.X :=
  (Equiv.ofBijective _ f.inside_union).toHomeomorphOfContinuousOpen
    (continuous_sigma_iff.mpr fun i => (f.item i).regular.contMDiff.continuous)
    (isOpenMap_sigma.mpr fun i => (f.item i).regular.isOpenMap)

lemma inside_embedding (i) : IsClosedEmbedding (f.item i).inside :=
  f.inside_homeo.isClosedEmbedding.comp .sigmaMk

variable {M : CompactPiece n} (g : BodyDecomposition ι M.body)

def compactPiece (M : CompactPiece n) (g : BodyDecomposition ι M.body) (i : ι) :
    CompactPiece n where
  bd := (g.part i).bd
  compact_edge := (g.edge_embedding i).compactSpace
  cell := {
    X := (g.part i).X
    hausdorff := (g.embedding i).isEmbedding.t2Space
    secondCountable := (g.embedding i).isEmbedding.isInducing.secondCountableTopology
    manifold := (g.part i).body
    compact := (g.embedding i).compactSpace
    orientation := Orientation.pullOrientation (g.item i).regular M.cell.orientation }

lemma positive_inside (i) :
    Orientation.PreservesOrientation (g.compactPiece M i).cell.orientation M.cell.orientation
      (g.item i).inside :=
  Orientation.positive_pullOrientation _ _

lemma interior (i) : OrientedOnInterior (g.compactPiece M i) M (g.item i).point :=
  ⟨_, g.positive_inside i, (g.item i).formula⟩

end BodyDecomposition

end

end OAI.Geometry.Manifold.Collars

/-! Strict maps of corners. -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting
open Set Function Filter _root_.Topology

variable {n : ℕ}
variable {T T' T'' : OpenManifold n}
variable {X Y X' Y' X'' Y'' : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] [TopologicalSpace X''] [TopologicalSpace Y'']
variable {A : CollaredManifold X T} {B : CollaredManifold Y T} {A' : CollaredManifold X' T'}
  {B' : CollaredManifold Y' T'}
  {A'' : CollaredManifold X'' T''} {B'' : CollaredManifold Y'' T''}

namespace BodyMap

def ReflectsCollar (g : BodyMap A A') : Prop :=
  ∀ x, x ∉ range A.collar.map → g.point x ∉ range A'.collar.map

theorem reflectsCollar_inl : (inl A A').ReflectsCollar := by
  rintro x h ⟨⟨y|y,t⟩,e⟩
  · exact h ⟨(y, t), Sum.inl_injective e⟩
  · cases e

theorem reflectsCollar_inr : (inr A A').ReflectsCollar := by
  rintro x h ⟨⟨y|y,t⟩,e⟩
  · cases e
  · exact h ⟨(y, t), Sum.inr_injective e⟩

theorem reflectsCollar_suit {e f} (h : A.PreservesCollar A' e f) : (suit h).ReflectsCollar := by
  rintro x k ⟨⟨y, t⟩, p⟩
  obtain ⟨z, rfl⟩ := e.surjective y
  exact k ⟨(z, t), f.injective ((h.map_collar z t).trans p)⟩

end BodyMap

variable {M M' M'' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M'']

structure CornerMap (L : Corner M A B) (R : Corner M' A' B') where
  point : M → M'
  leftMap : BodyMap A A'
  rightMap : BodyMap B B'
  far_leftMap : leftMap.ReflectsCollar
  far_rightMap : rightMap.ReflectsCollar
  seam : leftMap.edge = rightMap.edge
  collar_leftMap : ∀ x t, point (L.red.map (x, t)) = R.red.map (leftMap.point x, t)
  collar_rightMap : ∀ y t, point (L.blue.map (y, t)) = R.blue.map (rightMap.point y, t)
  inside : L.inner.domain.X → R.inner.domain.X
  localDiffeo : L.inner.domain.atlas.LocalDiffeo R.inner.domain.atlas inside
  formula : ∀ x, R.inner.f (inside x) = point (L.inner.f x)

namespace CornerMap

variable {L : Corner M A B} {R : Corner M' A' B'} (g : CornerMap L R)

def swap : CornerMap L.swap R.swap :=
  ⟨g.point, g.rightMap, g.leftMap, g.far_rightMap, g.far_leftMap, g.seam.symm,
    g.collar_rightMap, g.collar_leftMap, g.inside, g.localDiffeo, g.formula⟩

def trans {S : Corner M'' A'' B''} (h : CornerMap R S) : CornerMap L S where
  point := h.point ∘ g.point
  leftMap := g.leftMap.trans h.leftMap
  rightMap := g.rightMap.trans h.rightMap
  far_leftMap x p := h.far_leftMap _ (g.far_leftMap x p)
  far_rightMap x p := h.far_rightMap _ (g.far_rightMap x p)
  seam := congr (congrArg Function.comp h.seam) g.seam
  collar_leftMap x t := (congrArg _ (g.collar_leftMap x t)).trans (h.collar_leftMap ..)
  collar_rightMap x t := (congrArg _ (g.collar_rightMap x t)).trans (h.collar_rightMap ..)
  inside := h.inside ∘ g.inside
  localDiffeo := g.localDiffeo.comp h.localDiffeo
  formula x := (h.formula _).trans (congrArg _ (g.formula x))

def reface (L : Corner M A B) {e f j} (u : A'.PreservesCollar A e f)
    (v : B'.PreservesCollar B e j) :
    CornerMap L (L.changeFaces u v) where
  point := id
  leftMap := .suit u.symm
  rightMap := .suit v.symm
  far_leftMap := BodyMap.reflectsCollar_suit _
  far_rightMap := BodyMap.reflectsCollar_suit _
  seam := rfl
  collar_leftMap x _ := congrArg L.red.map (Prod.ext (f.apply_symm_apply x).symm rfl)
  collar_rightMap x _ := congrArg L.blue.map (Prod.ext (j.apply_symm_apply x).symm rfl)
  inside := id
  localDiffeo := SmoothStructure.id_local _
  formula _ := rfl

variable (L R) in
def inl : CornerMap L (L.sum R) :=
  ⟨Sum.inl, .inl A A', .inl B B', BodyMap.reflectsCollar_inl, BodyMap.reflectsCollar_inl,
    rfl, fun _ _ => rfl, fun _ _ => rfl, Sum.inl, SmoothStructure.localDiffeo_inl _ _, fun _ => rfl⟩

variable (L R) in
def inr : CornerMap R (L.sum R) :=
  ⟨Sum.inr, .inr A A', .inr B B', BodyMap.reflectsCollar_inr, BodyMap.reflectsCollar_inr,
    rfl, fun _ _ => rfl, fun _ _ => rfl, Sum.inr, SmoothStructure.localDiffeo_inr _ _, fun _ => rfl⟩

section
open Gluing.PairedCylinder
variable {S S' : OpenManifold n}
variable {C : BoundaryPairing T S (OpenManifold.empty n)}
  {D : BoundaryPairing T' S' (OpenManifold.empty n)}
  (P : Corner M A (manifold C)) (Q : Corner M' A' (manifold D))

def west : CornerMap P (P.amalgam Q) :=
  (inl P Q).trans (reface (P.sum Q) (.refl _) (sum_preservesCollar C D))

def east : CornerMap Q (P.amalgam Q) :=
  (inr P Q).trans (reface (P.sum Q) (.refl _) (sum_preservesCollar C D))

end

variable {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
  (P : CollarGluing A.collar B.collar Z) (Q : CollarGluing A'.collar B'.collar Z')

def edge : Z → Z' :=
  P.pushout.desc (Q.i ∘ g.leftMap.point) (Q.j ∘ g.rightMap.point)

lemma edge_leftMap (x) : g.edge P Q (P.i x) = Q.i (g.leftMap.point x) := P.pushout.desc_left x

lemma edge_rightMap (y) : g.edge P Q (P.j y) = Q.j (g.rightMap.point y) := by
  refine P.pushout.desc_right ?_ y
  intro s
  change Q.i (g.leftMap.point (A.collar.boundary s)) = Q.j (g.rightMap.point (B.collar.boundary s))
  rw [g.leftMap.map_boundary, g.rightMap.map_boundary, g.seam]
  exact Q.pushout.commutes _

lemma edge_swap : g.swap.edge P.swap Q.swap = g.edge P Q := by
  apply P.pushout.unique
  · intro x; rw [g.edge_leftMap]; exact g.swap.edge_rightMap P.swap Q.swap x
  · intro y; rw [g.edge_rightMap]; exact g.swap.edge_leftMap P.swap Q.swap y

lemma edge_run (x t) :
    g.edge P Q (P.tube (x, t)) = Q.tube (g.leftMap.edge x, t) := by
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [P.tube_pos, g.edge_rightMap, g.rightMap.collar, Q.tube_pos, g.seam]
  · rw [P.tube_neg, g.edge_leftMap, g.leftMap.collar, Q.tube_neg]

variable {a : SmoothStructure Z (n+1)} {b : SmoothStructure Z' (n+1)} (h : P.Smooth a)
  (k : Q.Smooth b)

include h k in
lemma edge_leftMap_localDiffeo (x) : a.LocalDiffeoAt b (g.edge P Q) (P.i x) := by
  by_cases e : x ∈ range A.collar.boundary
  · obtain ⟨x, rfl⟩ := e
    rw [← P.tube_zero]
    apply SmoothStructure.LocalDiffeoAt.cancel_right (h.tube_local (x, 0))
    rw [show g.edge P Q ∘ P.tube = Q.tube ∘ Prod.map g.leftMap.edge id from
      funext fun _ => g.edge_run ..]
    exact ((g.leftMap.localDiffeo.prod bandAtlas.id_local).comp k.tube_local) _
  obtain ⟨x, rfl⟩ := (A.mem_inner_iff x).mpr e
  apply SmoothStructure.LocalDiffeoAt.cancel_right (h.red x)
  rw [show g.edge P Q ∘ P.i ∘ A.inner.f = (Q.i ∘ A'.inner.f) ∘ g.leftMap.inside from
    funext fun _ => (g.edge_leftMap ..).trans (congrArg Q.i (g.leftMap.formula _).symm)]
  exact (g.leftMap.regular.comp k.red) _

include h k in
lemma edge_localDiffeo : a.LocalDiffeo b (g.edge P Q) := by
  intro z
  rcases P.pushout.onto z with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact g.edge_leftMap_localDiffeo P Q h k x
  rw [← g.edge_swap]
  exact g.swap.edge_leftMap_localDiffeo P.swap Q.swap h.flip k.flip y

open Gluing.Rounding
variable (m : Rounding.CornerMap)

lemma edge_tile (x t) :
    Prod.map (g.edge P Q) id (P.tile m (x, t)) = Q.tile m (g.leftMap.point x, t) := by
  by_cases e : x ∈ range A.collar.map
  · obtain ⟨⟨x, s⟩, rfl⟩ := e
    rw [P.tile_collar, g.leftMap.collar, Q.tile_collar]
    exact Prod.ext (g.edge_run ..) rfl
  rw [P.tile_off _ _ _ e, Q.tile_off _ _ _ (g.far_leftMap _ e)]
  exact Prod.ext (g.edge_leftMap ..) rfl

lemma point_rounding (z : Z × Half) :
    g.point (P.rounding m L z) = Q.rounding m R (Prod.map (g.edge P Q) id z) := by
  rcases P.tiles_cover m z with ⟨⟨x,t⟩,rfl⟩|⟨⟨y,t⟩,rfl⟩
  · rw [P.rounding_red, g.edge_tile, Q.rounding_red]
    exact g.collar_leftMap x t
  rw [P.rounding_blue, ← g.edge_swap, g.swap.edge_tile, Q.rounding_blue]
  exact g.collar_rightMap y t

include g in
def round [T2Space X] [T2Space Y] [CompactSpace T.X]
    [T2Space X'] [T2Space Y'] [CompactSpace T'.X] :
    BodyMap (P.roundCorner m L a h) (Q.roundCorner m R b k) where
  point := g.point
  edge := g.edge P Q
  inside := g.inside
  localDiffeo := g.edge_localDiffeo P Q h k
  regular := g.localDiffeo
  collar x t := g.point_rounding P Q m (x, t)
  formula := g.formula

end CornerMap

end

end OAI.Geometry.Manifold.Collars
