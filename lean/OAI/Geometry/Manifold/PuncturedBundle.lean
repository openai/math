import OAI.Geometry.Manifold.Surface.RiemannSphere

/-!
Remove a family of disjoint open disks from the fibers of a sphere bundle over a collared surface.
The remaining total space has two faces, one over the base boundary and one along the circles
bounding the disks.
-/

/-! ## Sheet parametrization over a collared base -/

namespace OAI.Geometry.Manifold.PuncturedBundle

open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold Surface Gluing
open scoped ContDiff
noncomputable section

variable {X X' Y Y' Z : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
 [TopologicalSpace Y'] [TopologicalSpace Z] {S B U : OpenManifold 1} {P : CollaredManifold X B}
   {Q : CollaredManifold Y S} {R : CollaredManifold Z U}
open IsLocalHomeomorph

lemma isLocalHomeomorph_prodMap {f : X → Y} {g : X' → Y'} (h : IsLocalHomeomorph f)
    (k : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨u, a, A⟩ := h x; obtain ⟨v, b, E⟩ := k y
  refine ⟨u.prod v, ⟨a, b⟩, funext ?_⟩
  rintro ⟨x, y⟩
  exact Prod.ext (congrFun A x) (congrFun E y)

lemma isLocalHomeomorph_of_comp {f : X → Z} {g : Z → Y} (w : IsLocalHomeomorph f)
    (k : IsLocalHomeomorph (g ∘ f)) :
    IsLocalHomeomorphOn g (range f) := image_univ (f := f) ▸ IsLocalHomeomorphOn.of_comp_right
      (IsLocalHomeomorph.isLocalHomeomorphOn k (s := univ))
        (IsLocalHomeomorph.isLocalHomeomorphOn w)

structure CollaredCover (P : CollaredManifold X B) (Q : CollaredManifold Y S) where
  projection : Y → X
  boundaryMap : S.X → B.X
  interiorMap : Q.inner.domain.X → P.inner.domain.X
  boundary_local : S.atlas.LocalDiffeo B.atlas boundaryMap
  interior_local : Q.inner.domain.atlas.LocalDiffeo P.inner.domain.atlas interiorMap
  map_collar t y : projection (Q.collar.map (y, t)) = P.collar.map (boundaryMap y, t)
  map_interior u : projection (Q.inner.f u) = P.inner.f (interiorMap u)
  preimage_collar : ∀ x a t, projection x = P.collar.map (a, t) → ∃ w, x = Q.collar.map (w, t)

namespace CollaredCover
variable (C : CollaredCover P Q)

lemma isLocalHomeomorph : IsLocalHomeomorph C.projection := by
  have h : IsLocalHomeomorph (C.projection ∘ Q.inner.f) := by
    rw [show C.projection ∘ Q.inner.f = P.inner.f ∘ C.interiorMap from funext C.map_interior]
    exact P.inner.open_emb.isLocalHomeomorph.comp (IsLocalDiffeomorph.isLocalHomeomorph
        C.interior_local)
  have k : IsLocalHomeomorph (C.projection ∘ Q.collar.map) := by
    rw [show C.projection ∘ Q.collar.map = P.collar.map ∘
        Prod.map C.boundaryMap _root_.id from funext fun x => C.map_collar ..]
    exact P.collar.emb.isLocalHomeomorph.comp (isLocalHomeomorph_prodMap
        (IsLocalDiffeomorph.isLocalHomeomorph C.boundary_local)
        IsOpenEmbedding.id.isLocalHomeomorph)
  intro x; rcases Q.inner_or_boundary x with H|⟨u,rfl⟩
  · exact isLocalHomeomorph_of_comp Q.inner.open_emb.isLocalHomeomorph h x H
  exact isLocalHomeomorph_of_comp Q.collar.emb.isLocalHomeomorph k _
    (mem_range_self (i := (u, (0 : Half))))

def sum (D : CollaredCover P R) : CollaredCover P (Q.sum R) where
  projection := Sum.elim C.projection D.projection
  boundaryMap := Sum.elim C.boundaryMap D.boundaryMap
  interiorMap := Sum.elim C.interiorMap D.interiorMap
  boundary_local := SmoothStructure.localDiffeo_of_sum _ _ _ C.boundary_local D.boundary_local
  interior_local := SmoothStructure.localDiffeo_of_sum _ _ _ C.interior_local D.interior_local
  map_collar u := by rintro (x|y); exact C.map_collar u x; exact D.map_collar u y
  map_interior := by rintro (x|y); exact C.map_interior x; exact D.map_interior y
  preimage_collar := by
    rintro (x|y) a t h
    · obtain ⟨w, rfl⟩ := C.preimage_collar x a t h; exact ⟨Sum.inl w, rfl⟩
    obtain ⟨w, rfl⟩ := D.preimage_collar y a t h; exact ⟨Sum.inr w, rfl⟩

def id (P : CollaredManifold X B) : CollaredCover P P :=
  ⟨_root_.id, _root_.id, _root_.id, B.atlas.id_local, P.inner.domain.atlas.id_local, fun _ _ => rfl,
    fun _ => rfl, fun _ a _ h => ⟨a, h⟩⟩

end CollaredCover

variable {c : ℝ} {C : CollaredCover P Q} {D : CollaredCover P R}

structure DiskFamily (C : CollaredCover P Q) (c : ℝ) where
  fiberChart : Y → openDisk c → RiemannSphere
  openEmbedding : IsOpenEmbedding (fun x : Y × openDisk c => (C.projection x.1, fiberChart x.1 x.2))
  interior_local : (Q.inner.domain.atlas.prod (planeStructure.restrict (openDisk c))).LocalDiffeo (P.inner.domain.atlas.prod RiemannSphere.smoothStructure)
    (fun x => (C.interiorMap x.1, fiberChart (Q.inner.f x.1) x.2))
  boundary_local : (S.atlas.prod (planeStructure.restrict (openDisk c))).LocalDiffeo (B.atlas.prod RiemannSphere.smoothStructure)
    (fun x => (C.boundaryMap x.1, fiberChart (Q.collar.boundary x.1) x.2))
  constant_collar : ∀ x t, fiberChart (Q.collar.map (x, t)) = fiberChart (Q.collar.boundary x)

namespace DiskFamily
variable (F : PuncturedBundle.DiskFamily C c)

def embedding (x : Y × openDisk c) : X × RiemannSphere := (C.projection x.1, F.fiberChart x.1 x.2)

def boundaryEmbedding (x : S.X × openDisk c) : B.X × RiemannSphere :=
  (C.boundaryMap x.1, F.fiberChart (Q.collar.boundary x.1) x.2)

def interiorEmbedding (x : Q.inner.domain.X × openDisk c) : P.inner.domain.X × RiemannSphere :=
  (C.interiorMap x.1, F.fiberChart (Q.inner.f x.1) x.2)

lemma embedding_collar (x v t) :
    F.embedding (Q.collar.map (x, t), v) = (P.collar.map ((F.boundaryEmbedding (x, v)).1, t),
        (F.boundaryEmbedding (x, v)).2) :=
  Prod.ext (C.map_collar ..) (congrFun (F.constant_collar x t) v)

lemma embedding_boundary (x : S.X × openDisk c) :
    F.embedding (Prod.map Q.collar.boundary id x) = Prod.map P.collar.boundary id
      (F.boundaryEmbedding x) :=
  F.embedding_collar x.1 x.2 0

lemma embedding_interior (x : Q.inner.domain.X × openDisk c) :
    F.embedding (Q.inner.f x.1, x.2) = (P.inner.f (F.interiorEmbedding x).1,
        (F.interiorEmbedding x).2) :=
  Prod.ext (C.map_interior x.1) rfl

lemma boundary_openEmbedding : IsOpenEmbedding F.boundaryEmbedding :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding F.boundary_local (fun {_ _} h =>
  (Q.collar.isClosedEmbedding_boundary.isEmbedding.prodMap (IsEmbedding.id (X:=openDisk c))).injective <| F.openEmbedding.injective
    ((F.embedding_boundary _).trans ((congrArg (Prod.map P.collar.boundary id) h).trans (F.embedding_boundary _).symm)))

-- Sum the cover components, provided the tubes are separate.
def sum (G : PuncturedBundle.DiskFamily D c) (A : Disjoint (range F.embedding)
      (range G.embedding)) :
    PuncturedBundle.DiskFamily (C.sum D) c where
  fiberChart := Sum.elim F.fiberChart G.fiberChart
  constant_collar := by rintro (x|x) y; exact F.constant_collar x y; exact G.constant_collar x y
  interior_local := SmoothStructure.localDiffeo_of_sum_prod _ _ _ _ F.interior_local G.interior_local
  boundary_local := SmoothStructure.localDiffeo_of_sum_prod _ _ _ _ F.boundary_local G.boundary_local
  openEmbedding := by
    let f := Sum.elim F.embedding G.embedding
    have l : Injective f := by
      rintro (x|y) (w|v) h
      · exact congrArg Sum.inl (F.openEmbedding.injective h)
      · exact False.elim (disjoint_left.mp A (mem_range_self x) ⟨_,
              (show F.embedding x = _ from h).symm⟩)
      · exact False.elim (disjoint_left.mp A ⟨_, h.symm⟩ (mem_range_self y))
      exact congrArg Sum.inr (G.openEmbedding.injective h)
    have k : IsLocalHomeomorph f := fun x => by
      cases x
      · exact isLocalHomeomorph_of_comp IsOpenEmbedding.inl.isLocalHomeomorph
          F.openEmbedding.isLocalHomeomorph (Sum.inl _) ⟨_, rfl⟩
      exact isLocalHomeomorph_of_comp IsOpenEmbedding.inr.isLocalHomeomorph
        G.openEmbedding.isLocalHomeomorph (Sum.inr _) ⟨_, rfl⟩
    have e :
        (fun (x : (Y ⊕ Z) × openDisk c) => ((C.sum D).projection x.1,
              Sum.elim F.fiberChart G.fiberChart x.1 x.2)) =
        f ∘ Homeomorph.sumProdDistrib := funext (by rintro ⟨x|y,w⟩ <;> rfl)
    rw [e]; exact (IsLocalHomeomorph.isOpenEmbedding_of_injective k l).comp Homeomorph.sumProdDistrib.isOpenEmbedding

end DiskFamily
end

end OAI.Geometry.Manifold.PuncturedBundle

namespace OAI.Geometry.Manifold.PuncturedBundle

open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold Surface Gluing
open scoped ContDiff
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace Z]

structure DiskWidth where
  thickness : CollarWidth
  radius : ℝ
  breadth_lt : thickness.outerRadius < radius

namespace DiskWidth
variable (W : DiskWidth)

lemma one_lt : 1 < W.radius := W.thickness.one_lt_outerRadius.trans W.breadth_lt

theorem disk_subset : closedUnitDisk ⊆ (openDisk W.radius).1 :=
  fun x hx => (mem_openDisk (r := W.radius)).2 (lt_of_le_of_lt ((mem_closedUnitDisk x).1 hx)
      W.one_lt)

def annulusChart (x : Circle × Band) : openDisk W.radius :=
  ⟨W.thickness.outward x, mem_openDisk.mpr ((W.thickness.norm_outward_lt x).trans W.breadth_lt)⟩

lemma annulusChart_zero (x : Circle) : (W.annulusChart (x, 0)).1 = (x : ℂ) :=
  W.thickness.outward_zero x

lemma annulusChart_mem_iff (x t) : (W.annulusChart (x, t)).1 ∈ unitDiskInterior ↔ t.val < 0 :=
  W.thickness.outward_mem_interior _

lemma annulusChart_local :
    (circleStructure.prod bandAtlas).LocalDiffeo (planeStructure.restrict (openDisk W.radius))
      W.annulusChart := fun x =>
  SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure)
      (openDisk W.radius) (W.annulusChart x)) Subtype.val_injective
    (W.thickness.localDiffeomorph_outward x)

lemma annulusChart_openEmbedding : IsOpenEmbedding W.annulusChart :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding W.annulusChart_local (fun {_ _} h =>
  W.thickness.injective_outward (congrArg Subtype.val h))

end DiskWidth

namespace DiskExterior
variable (W : DiskWidth) (f : Y × openDisk W.radius → X)

variable {W} in
def region (c : ℝ) (f : Y × openDisk c → X) : Set X :=
  (f '' (univ ×ˢ (Subtype.val ⁻¹' unitDiskInterior)))ᶜ

variable {W} in
def openExterior (c : ℝ) (f : Y × openDisk c → X) : Set X :=
  (f '' (univ ×ˢ (Subtype.val ⁻¹' closedUnitDisk)))ᶜ

omit [TopologicalSpace Y] [TopologicalSpace X] in
lemma openExterior_subset : openExterior W.radius f ⊆ region W.radius f :=
  compl_subset_compl.mpr (image_mono (fun _ hk => ⟨hk.1, Metric.ball_subset_closedBall hk.2⟩))

lemma isOpen_openExterior [CompactSpace Y] [T2Space X] (h : Continuous f) :
    IsOpen (openExterior W.radius f) := by
  rw [openExterior]
  let D : closedUnitDisk → openDisk W.radius := inclusion W.disk_subset
  have I : f '' (univ ×ˢ (Subtype.val ⁻¹' closedUnitDisk)) = range (f ∘ Prod.map id D) := by
    ext x; constructor
    · rintro ⟨⟨z, t⟩, ⟨-, H⟩, rfl⟩; exact ⟨(z, ⟨t, H⟩), rfl⟩
    rintro ⟨⟨a, t⟩, rfl⟩; exact ⟨(a, D t), ⟨mem_univ a, t.2⟩, rfl⟩
  rw [I]; exact (isCompact_range (h.comp (continuous_id.prodMap (continuous_inclusion W.disk_subset)))).isClosed.isOpen_compl

def bicollar : (Circle × Y) × Band → X := fun x => f (x.1.2, W.annulusChart (x.1.1, x.2))

lemma bicollar_openEmbedding (h : IsOpenEmbedding f) : IsOpenEmbedding (bicollar W f) :=
  h.comp ((IsOpenEmbedding.id.prodMap W.annulusChart_openEmbedding).comp
    (((Homeomorph.prodComm Circle Y).prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodAssoc ..)).isOpenEmbedding)

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma mem_iff_norm (h : Injective f) (u : Y × openDisk W.radius) :
    f u ∈ region W.radius f ↔ 1 ≤ ‖(u.2 : ℂ)‖ :=
  (not_congr (h.mem_set_image.trans <| (and_iff_right (mem_univ _)).trans mem_openDisk)).trans not_lt

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma bicollar_mem_iff (h : Injective f) (t u) :
    bicollar W f (t, u) ∈ region W.radius f ↔ 0 ≤ u.val :=
  (not_congr (h.mem_set_image.trans <| (and_iff_right (mem_univ _)).trans (W.annulusChart_mem_iff ..))).trans not_lt

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma diff_boundary (h : Injective f) :
    region W.radius f \ range (fun x => bicollar W f (x, 0)) = openExterior W.radius f := by
  ext x; constructor
  · rintro ⟨H, P⟩ ⟨⟨a, t⟩, ⟨-, k⟩, rfl⟩
    have E : ‖(t : ℂ)‖ = 1 :=
      le_antisymm ((mem_closedUnitDisk _).1 k) ((mem_iff_norm W f h (a, t)).1 H)
    let x : Circle := ⟨(t : ℂ), mem_sphere_zero_iff_norm.2 E⟩
    exact P ⟨(x, a), congrArg f (Prod.ext rfl (Subtype.ext (W.annulusChart_zero x)))⟩
  intro H; refine ⟨openExterior_subset W f H, ?_⟩; rintro ⟨⟨a, t⟩, rfl⟩
  exact H ⟨_, ⟨mem_univ _, (mem_closedUnitDisk _).2
        (Eq.trans (congrArg norm (W.annulusChart_zero a)) a.norm_coe |>.le)⟩, rfl⟩

def collarData [CompactSpace Y] [T2Space X] (h : IsOpenEmbedding f) :
    OneSidedRegion (Circle × Y) (region W.radius f) :=
  ⟨bicollar W f, bicollar_openEmbedding W f h, bicollar_mem_iff W f h.injective,
      (diff_boundary W f h.injective).symm ▸ isOpen_openExterior W f h.continuous⟩

variable {n : ℕ} {B : OpenManifold 1} [CompactSpace B.X] [T2Space X]

def body (f : B.X × openDisk W.radius → X) (A : SmoothStructure X 3) (h : IsOpenEmbedding f)
    (l : (B.atlas.prod (planeStructure.restrict (openDisk W.radius))).LocalDiffeo A f) :
      CollaredManifold (region W.radius f) (smoothCircle.prod B) :=
  OneSidedRegion.manifold (T := smoothCircle.prod B) (collarData W f h) A
    (SmoothStructure.LocalDiffeo.comp
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
          (SmoothStructure.prodComm circleStructure B.atlas).isLocalDiffeomorph bandAtlas.id_local)
      (SmoothStructure.prodAssoc B.atlas circleStructure bandAtlas).isLocalDiffeomorph)
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod B.atlas.id_local W.annulusChart_local) l))

end DiskExterior
end

end OAI.Geometry.Manifold.PuncturedBundle

/-! The topology of this model is compact, including the corner tori. -/

namespace OAI.Geometry.Manifold.PuncturedBundle

open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold Surface Gluing
open scoped ContDiff
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
 {S B : OpenManifold 1} {P : CollaredManifold X B} {Q : CollaredManifold Y S}
   {C : CollaredCover P Q}

namespace DiskFamily
variable {c : ℝ} (F : PuncturedBundle.DiskFamily C c)

def exterior := DiskExterior.region c F.embedding

def boundaryExterior := DiskExterior.region c F.boundaryEmbedding

lemma collar_mem_iff {p : B.X} {t} {u : RiemannSphere} :
    (P.collar.map (p, t), u) ∈ F.exterior ↔ (p, u) ∈ F.boundaryExterior := by
  apply not_congr
  constructor
  · rintro ⟨⟨a, z⟩, E, A⟩
    obtain ⟨w, rfl⟩ := C.preimage_collar a p t (Prod.mk.inj A).1
    rw [F.embedding_collar] at A; obtain ⟨k, l⟩ := Prod.mk.inj A
    exact ⟨(w, z), ⟨mem_univ _, E.2⟩, Prod.ext (Prod.mk.inj (P.collar.emb.injective k)).1 l⟩
  rintro ⟨⟨x, z⟩, E, A⟩
  exact ⟨(Q.collar.map (x, t), z), ⟨mem_univ _, E.2⟩, (F.embedding_collar x z t).trans
    (Prod.ext (congrArg P.collar.map (Prod.ext ((Prod.mk.inj A).1) rfl)) ((Prod.mk.inj A).2))⟩

def liftCollar (x : F.boundaryExterior × Half) : F.exterior :=
  ⟨(P.collar.map (x.1.1.1, x.2), x.1.1.2), F.collar_mem_iff.mpr x.1.2⟩

lemma mem_range_liftCollar (x : F.exterior) :
    x ∈ range F.liftCollar ↔ x.val.1 ∈ range P.collar.map := by
  constructor
  · rintro ⟨v, rfl⟩; exact mem_range_self _
  obtain ⟨⟨a, b⟩, h⟩ := x; rintro ⟨⟨y, w⟩, e : _ = a⟩; subst a
  exact ⟨(⟨(y, b), F.collar_mem_iff.mp h⟩, w), rfl⟩

lemma mem_range_liftBoundary (x : F.exterior) :
    x ∈ range (F.liftCollar ∘ zeroSection) ↔ x.val.1 ∈ range P.collar.boundary := by
  constructor
  · rintro ⟨v, rfl⟩; exact mem_range_self _
  obtain ⟨⟨a, b⟩, h⟩ := x; rintro ⟨v, e : _ = a⟩; subst a
  exact ⟨⟨(v, b), F.collar_mem_iff.mp h⟩, rfl⟩

def baseCollar : Collar F.boundaryExterior F.exterior where
  map := F.liftCollar
  emb := by
    have k : IsEmbedding (Subtype.val ∘ F.liftCollar) :=
      (P.collar.prodRight RiemannSphere).emb.1.comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 k, ?_⟩
    rw [show range F.liftCollar = (Prod.fst ∘ Subtype.val) ⁻¹' range P.collar.map from ext
        F.mem_range_liftCollar]
    exact P.collar.emb.2.preimage (continuous_fst.comp continuous_subtype_val)
  closed := by
    rw [show range _ = (Prod.fst ∘ Subtype.val) ⁻¹' range P.collar.boundary from ext
        F.mem_range_liftBoundary]
    exact P.collar.closed.preimage (continuous_fst.comp continuous_subtype_val)

lemma isClosed_exterior : IsClosed F.exterior := (F.openEmbedding.isOpenMap _ (isOpen_univ.prod
  (openUnitDisk.2.preimage continuous_subtype_val))).isClosed_compl

lemma isClosed_boundaryExterior : IsClosed F.boundaryExterior :=
  (F.boundary_openEmbedding.isOpenMap _ (isOpen_univ.prod
  (openUnitDisk.2.preimage continuous_subtype_val))).isClosed_compl

instance [CompactSpace B.X] : CompactSpace F.boundaryExterior :=
  isCompact_iff_compactSpace.mp F.isClosed_boundaryExterior.isCompact

instance [CompactSpace X] : CompactSpace F.exterior :=
  isCompact_iff_compactSpace.mp F.isClosed_exterior.isCompact

variable (W : DiskWidth) (F : PuncturedBundle.DiskFamily C W.radius)

variable [CompactSpace Y] [T2Space X] [CompactSpace S.X] [T2Space B.X]

def fiberCollar : Collar (Circle × Y) F.exterior :=
  (DiskExterior.collarData W F.embedding F.openEmbedding).collar

def baseFace : CollaredManifold F.boundaryExterior (smoothCircle.prod S) :=
  DiskExterior.body W F.boundaryEmbedding (B.atlas.prod RiemannSphere.smoothStructure)
    F.boundary_openEmbedding F.boundary_local

def cornerCollars :
    CornerCollars F.exterior (Q.prodLeft smoothCircle).collar (F.baseFace W).collar := by
  refine ⟨F.fiberCollar W, F.baseCollar, ?_⟩
  rintro ⟨α, y⟩ ⟨⟨p, u⟩, h⟩ t v
  change (F.fiberCollar W).map _ = F.liftCollar (Subtype.mk (p, u) h, v) ↔ _
  constructor
  · intro e
    have I : F.embedding (y, W.annulusChart (α, Band.pos t)) = (P.collar.map (p, v), u) :=
      congrArg Subtype.val e
    obtain ⟨w, rfl⟩ := C.preimage_collar y p v (Prod.mk.inj I).1
    rw [F.embedding_collar] at I; obtain ⟨l, k⟩ := Prod.mk.inj I
    exact ⟨(α, w), rfl, Subtype.ext (Prod.ext (Prod.mk.inj (P.collar.emb.injective l)).1 k)⟩
  rintro ⟨⟨β, p'⟩, k, l⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (β, Q.collar.map (p', v)) = (α, y) from k)
  rw [← l]; exact Subtype.ext (F.embedding_collar p' _ v)

omit [CompactSpace S.X] [T2Space B.X] in
lemma mem_openExterior_iff (x : F.exterior) :
    x.val ∈ DiskExterior.openExterior W.radius F.embedding ↔ x ∉
      range (F.fiberCollar W).boundary := by
  rw [← DiskExterior.diff_boundary W F.embedding F.openEmbedding.injective]
  exact (DiskExterior.collarData W _ F.openEmbedding).mem_inside_iff x

lemma mem_interior_iff (x : F.exterior) :
    x ∉ (F.cornerCollars W).faces ↔ x.val ∈ DiskExterior.openExterior W.radius F.embedding ∧
      x.val.1 ∈ range P.inner.f := by
  rw [P.mem_inner_iff, ← F.mem_range_liftBoundary x, F.mem_openExterior_iff W]
  exact not_or

def productPatch : Patch (X × RiemannSphere) 4 :=
  P.inner.prod (Patch.identity RiemannSphere.smoothSphere)

omit [T2Space X] [T2Space B.X] in
lemma mem_range_productPatch (x : X × RiemannSphere) :
    x ∈ range (productPatch (P := P)).f ↔ x.1 ∈ range P.inner.f :=
  (Patch.prod_range P.inner _ x).trans (and_iff_left (mem_range_self (f := id) _))

def innerDomain : Opens (productPatch (P := P)).domain.X :=
  ⟨(productPatch (P := P)).f ⁻¹' DiskExterior.openExterior W.radius F.embedding,
  (DiskExterior.isOpen_openExterior W _ F.openEmbedding.continuous).preimage (productPatch (P := P)).open_emb.continuous⟩

def inclusion : F.innerDomain W → F.exterior :=
  fun x => ⟨(productPatch (P := P)).f x.val, DiskExterior.openExterior_subset W _ x.2⟩

lemma range_inclusion (x : F.exterior) :
    x ∈ range (F.inclusion W) ↔ x ∉ (F.cornerCollars W).faces := by
  rw [F.mem_interior_iff]; constructor
  · rintro ⟨v, rfl⟩; exact ⟨v.2, mem_range_productPatch _ |>.mp (mem_range_self (f := (productPatch (P := P)).f) (v.val))⟩
  rintro ⟨l, k⟩; obtain ⟨u, e⟩ := (mem_range_productPatch _).mpr k; exact ⟨⟨u, show (productPatch (P := P)).f u ∈ DiskExterior.openExterior W.radius F.embedding from e.symm ▸ l⟩, Subtype.ext e⟩

def interiorPatch : Patch F.exterior 4 := by
  refine ⟨(productPatch (P := P)).domain.restrict (F.innerDomain W), F.inclusion W,
      ⟨IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.mp ?_, ?_⟩⟩
  · exact (productPatch (P := P)).open_emb.1.comp IsEmbedding.subtypeVal
  change IsOpen (range (F.inclusion W))
  rw [show range _ = ((F.cornerCollars W).faces)ᶜ from ext (F.range_inclusion W)]; exact (F.cornerCollars W).isClosed_faces.isOpen_compl

def corner : Corner F.exterior (Q.prodLeft smoothCircle) (F.baseFace W) := by
  let A := Q.prodLeft smoothCircle; let V := F.baseFace W; let I := F.interiorPatch W; let D := F.cornerCollars W
  refine { toCornerCollars := D, inner := I, range_iff := F.range_inclusion W, red_local := ?_, blue_local := ?_ }
  · let f := I.pull D.innerCollar fun x => (F.range_inclusion W _).2 (D.innerCollar_not_faces x)
    change ((circleStructure.prod Q.inner.domain.atlas).prod unitIntervalAtlas).LocalDiffeo
      ((productPatch (P := P)).domain.atlas.restrict (F.innerDomain W)) f
    have H : Subtype.val ∘ f = F.interiorEmbedding ∘ Prod.map id (W.annulusChart ∘ positiveSide) ∘
        SmoothStructure.prodAssoc Q.inner.domain.atlas circleStructure unitIntervalAtlas ∘ Prod.map (Prod.swap (α := Circle) (β := Q.inner.domain.X)) id := by
      funext x; apply (productPatch (P := P)).open_emb.injective; change ((I.f (f x)) : X × RiemannSphere) = _
      rw [show I.f (f x) = D.innerCollar x from I.map_pull ..]
      exact F.embedding_interior (((x.1 : Circle × Q.inner.domain.X).2),
          W.annulusChart (((x.1 : Circle × Q.inner.domain.X).1), posBand x.2))
    intro x
    apply SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion
        (A := (productPatch (P := P)).domain.atlas) (F.innerDomain W) (f x)) Subtype.val_injective
    erw [H]
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
        (SmoothStructure.prodComm circleStructure Q.inner.domain.atlas).isLocalDiffeomorph
        unitIntervalAtlas.id_local)
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodAssoc Q.inner.domain.atlas circleStructure unitIntervalAtlas).isLocalDiffeomorph
        (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod Q.inner.domain.atlas.id_local (SmoothStructure.LocalDiffeo.comp (localDiffeo_positiveSide circleStructure) W.annulusChart_local)) F.interior_local)) x
  let f := I.pull D.swap.innerCollar fun x => (F.range_inclusion W _).2 (by rw [← D.faces_swap]; exact D.swap.innerCollar_not_faces x)
  let U := (DiskExterior.collarData W _ F.boundary_openEmbedding).inside
  let K := (B.atlas.prod RiemannSphere.smoothStructure).restrict U
  change (K.prod unitIntervalAtlas).LocalDiffeo ((productPatch (P := P)).domain.atlas.restrict
      (F.innerDomain W)) f
  have H :
      Subtype.val ∘ f = (Prod.map P.innerCollar id) ∘ SmoothStructure.swapLast B.atlas
        RiemannSphere.smoothStructure unitIntervalAtlas ∘
      Prod.map (Subtype.val : U → B.X × RiemannSphere) id := by
    funext x; apply (productPatch (P := P)).open_emb.injective; change ((I.f (f x)) : X × RiemannSphere) = _
    rw [show I.f (f x) = D.swap.innerCollar x from I.map_pull ..]
    exact Prod.ext (P.map_innerCollar (((x.1 : U).val).1, x.2)).symm rfl
  intro x
  apply SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion
      (A := (productPatch (P := P)).domain.atlas) (F.innerDomain W) (f x)) Subtype.val_injective
  erw [H]; exact SmoothStructure.LocalDiffeo.comp
    (SmoothStructure.LocalDiffeo.prod (SmoothStructure.localDiffeoAt_inclusion (A := B.atlas.prod RiemannSphere.smoothStructure) U) unitIntervalAtlas.id_local)
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.swapLast B.atlas RiemannSphere.smoothStructure unitIntervalAtlas).isLocalDiffeomorph
      (SmoothStructure.LocalDiffeo.prod P.innerCollar_local RiemannSphere.smoothStructure.id_local)) x

end DiskFamily
end

end OAI.Geometry.Manifold.PuncturedBundle

/-! ## Flow of disks with planar coordinates -/

namespace OAI.Geometry.Manifold.PuncturedBundle

open Set TopologicalSpace Filter _root_.Topology Surface Surface.RiemannSphere Gluing Function
  _root_.Manifold Metric
open scoped ContDiff
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
 {S B : OpenManifold 1} {P : CollaredManifold X B} {Q : CollaredManifold Y S}

structure IsCenter (Q : CollaredManifold Y S) (f : Y → ℂ) : Prop where
  continuous : Continuous f
  smooth_interior : Q.inner.domain.atlas.SmoothMap planeStructure (f ∘ Q.inner.f)
  constant_collar : ∀ x t, f (Q.collar.map (x, t)) = f (Q.collar.boundary x)

variable {f : Y → ℂ}
namespace IsCenter
variable (F : IsCenter Q f)
include F
lemma smooth_boundary : S.atlas.SmoothMap planeStructure (f ∘ Q.collar.boundary) := by
  let k : OpenUnit := ⟨1/2, by norm_num⟩
  rw [show f ∘ Q.collar.boundary = ((f ∘ Q.inner.f) ∘ Q.innerCollar) ∘
      (fun x => (x, k)) from funext fun x => by
    simp only [comp_apply, Q.map_innerCollar]; exact (F.constant_collar ..).symm]
  exact (ContMDiff.comp F.smooth_interior (IsLocalDiffeomorph.contMDiff Q.innerCollar_local)).comp
    (ContMDiff.prodMk contMDiff_id contMDiff_const)

end IsCenter

namespace RoundDisks
variable (R : Pants.RoundDisk)

def affineMap (f : X → ℂ) : X × ℂ → X × ℂ := fun u => (u.1, R.affineEquiv (f u.1) u.2)

def affineHomeomorph (f : X → ℂ) (h : Continuous f) : X × ℂ ≃ₜ X × ℂ where
  toFun := affineMap R f
  invFun x := (x.1, (R.affineEquiv (f x.1)).symm x.2)
  left_inv x := Prod.ext rfl (Diffeomorph.symm_apply_apply (R.affineEquiv _) x.2)
  right_inv x := Prod.ext rfl (Diffeomorph.apply_symm_apply (R.affineEquiv _) x.2)
  continuous_toFun := continuous_fst.prodMk ((h.comp continuous_fst).add (continuous_snd.const_smul R.scale))
  continuous_invFun := continuous_fst.prodMk ((continuous_snd.sub (h.comp continuous_fst)).const_smul R.scale⁻¹)

def affineDiffeomorph {n : ℕ} (A : SmoothStructure X n) (f : X → ℂ)
    (h : A.SmoothMap planeStructure f) :
    (A.prod planeStructure).Diffeo (A.prod planeStructure) where
  toEquiv := affineHomeomorph R f (ContMDiff.continuous h)
  contMDiff_toFun := by
    change ContMDiff (A.I.prod (modelWithCornersSelf ℝ ℂ)) (A.I.prod (modelWithCornersSelf ℝ ℂ)) ∞
      (fun x : X × ℂ => (x.1, f x.1+ R.scale • x.2))
    exact ContMDiff.prodMk contMDiff_fst (ContMDiff.add (ContMDiff.comp
          (show ContMDiff A.I (modelWithCornersSelf ℝ ℂ) ∞ f from h) contMDiff_fst)
        ((contMDiff_const (I' := modelWithCornersSelf ℝ ℝ) (c := R.scale)).smul contMDiff_snd))
  contMDiff_invFun := by
    change ContMDiff (A.I.prod (modelWithCornersSelf ℝ ℂ)) (A.I.prod (modelWithCornersSelf ℝ ℂ)) ∞
      (fun x : X × ℂ => (x.1, R.scale⁻¹ • (x.2 - f x.1)))
    exact ContMDiff.prodMk contMDiff_fst (ContMDiff.smul (contMDiff_const
          (I' := modelWithCornersSelf ℝ ℝ) (c := R.scale⁻¹)) (contMDiff_snd.sub
          (ContMDiff.comp (show ContMDiff A.I (modelWithCornersSelf ℝ ℂ) ∞ f from h)
            contMDiff_fst)))

variable {R} (C : CollaredCover P Q)
-- No tangle over one base value.

def FiberwiseDisjoint (R : Pants.RoundDisk) (C : CollaredCover P Q) (f : Y → ℂ) : Prop :=
  ∀ y z, C.projection y = C.projection z → y ≠ z → Disjoint (range (R.affineChart (f y)).map)
    (range (R.affineChart (f z)).map)

def finiteFamily (F : IsCenter Q f) (L : FiberwiseDisjoint R C f) :
    PuncturedBundle.DiskFamily C R.radius where
  fiberChart x := (R.affineChart (f x)).map
  constant_collar x t := by rw [F.constant_collar]
  interior_local := by
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
        Q.inner.domain.atlas.id_local (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure)
          (openDisk R.radius)))
      (SmoothStructure.LocalDiffeo.comp (affineDiffeomorph R Q.inner.domain.atlas _ F.smooth_interior).isLocalDiffeomorph
        (SmoothStructure.LocalDiffeo.prod C.interior_local localDiffeomorph_ofComplex))
  boundary_local := by
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod S.atlas.id_local
        (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) (openDisk R.radius)))
      (SmoothStructure.LocalDiffeo.comp (affineDiffeomorph R S.atlas (f ∘ Q.collar.boundary) F.smooth_boundary).isLocalDiffeomorph
        (SmoothStructure.LocalDiffeo.prod C.boundary_local localDiffeomorph_ofComplex))
  openEmbedding := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ ?_
    · exact (isLocalHomeomorph_prodMap C.isLocalHomeomorph
          isOpenEmbedding_ofComplex.isLocalHomeomorph).comp
        ((affineHomeomorph R f F.continuous).isLocalHomeomorph.comp
        (IsOpenEmbedding.id.prodMap (openDisk R.radius).2.isOpenEmbedding_subtypeVal).isLocalHomeomorph)
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    obtain rfl : x = y :=
      by_contra fun P => disjoint_left.mp (L _ _ (congrArg Prod.fst h) P) (mem_range_self v)
      ⟨_, (congrArg Prod.snd h).symm⟩
    exact Prod.ext rfl ((R.affineChart (f x)).injective (congrArg Prod.snd h))

variable (R)

def infinityFamily (P : CollaredManifold X B) :
    PuncturedBundle.DiskFamily (CollaredCover.id P) R.radius where
  fiberChart _ := R.infinityChart.map
  openEmbedding := IsOpenEmbedding.id.prodMap R.infinityChart.isOpenEmbedding
  interior_local := SmoothStructure.LocalDiffeo.prod P.inner.domain.atlas.id_local R.infinityChart.localDiffeomorph
  boundary_local := SmoothStructure.LocalDiffeo.prod B.atlas.id_local R.infinityChart.localDiffeomorph
  constant_collar _ _ := rfl

end RoundDisks
end

end OAI.Geometry.Manifold.PuncturedBundle
