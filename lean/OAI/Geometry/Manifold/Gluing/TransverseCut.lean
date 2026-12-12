import OAI.Geometry.Manifold.Gluing.CollarGluing

/-!
A separating bicollar cuts a manifold into two pieces. When it meets the boundary collar in product
coordinates, the pieces carry corner structures that glue back to the original manifold.
-/

/-! ## Reading a `CollaredManifold` structure off slab coordinates of a boundary -/

namespace OAI.Geometry.Manifold.Gluing

open Filter Function Set _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable {n : ℕ} {X Y K M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  [TopologicalSpace M]

/-- A relative wall cut by an open slab in the ambient space. -/
structure OneSidedRegion (T : Type) [TopologicalSpace T] (Q : Set M) where
  tube : T × Band → M
  open_emb : IsOpenEmbedding tube
  mem_iff t x : tube (t, x) ∈ Q ↔ 0 ≤ x.val
  isOpen_inside : IsOpen (Q \ (range (fun t => tube (t, 0))))

namespace OneSidedRegion
variable {Q : Set M} (F : OneSidedRegion K Q)

def halfTube : K × Half → Q :=
  fun t => ⟨F.tube (intoR t), (F.mem_iff _ _).2 t.2.property.1⟩

lemma nonneg_iff (t : Band) : 0 ≤ t.val ↔ t ∈ range Band.pos := by
  constructor
  · intro h; exact ⟨⟨t.val, h, t.2.2⟩, rfl⟩
  rintro ⟨b, rfl⟩; exact b.2.1

lemma isOpenEmbedding_halfTube : IsOpenEmbedding F.halfTube := by
  have h : IsEmbedding (Subtype.val ∘ F.halfTube) :=
    F.open_emb.1.comp (bandPushout.closed_right.isEmbedding)
  refine ⟨IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.1 h, ?_⟩
  rw [show range F.halfTube = Subtype.val ⁻¹' range F.tube by
    ext x; constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
    rintro ⟨⟨a, t⟩, e⟩; obtain ⟨t, rfl⟩ := (nonneg_iff t).1 ((F.mem_iff a t).1 (e.symm ▸ x.2))
    exact ⟨(a, t), Subtype.ext e⟩]
  exact F.open_emb.isOpen_range.preimage continuous_subtype_val

def inside : Opens M := ⟨_, F.isOpen_inside⟩

def i : F.inside → Q := inclusion (show F.inside.1 ⊆ Q from sdiff_subset)

theorem i_emb : IsOpenEmbedding F.i :=
  IsOpenEmbedding.inclusion (show F.inside.1 ⊆ Q from sdiff_subset)
    (F.isOpen_inside.preimage continuous_subtype_val)

lemma mem_inside_iff (x : Q) : (x : M) ∈ F.inside ↔ x ∉ range (F.halfTube ∘ zeroSection) := by
  change _ ∧ _ ↔ _; rw [and_iff_right x.2]
  exact not_congr ⟨fun ⟨t, h⟩ => ⟨_, Subtype.ext h⟩, fun ⟨t, h⟩ => ⟨t, congrArg Subtype.val h⟩⟩

lemma i_range (x : Q) : x ∈ range F.i ↔ x ∉ range (F.halfTube ∘ zeroSection) :=
  (show x ∈ range F.i ↔ (x : M) ∈ F.inside from ⟨fun ⟨t, h⟩ => (show t.val =
          (x : M) from congrArg Subtype.val h) ▸ t.2,
    fun h => ⟨Subtype.mk (x : M) h, rfl⟩⟩).trans (F.mem_inside_iff x)

def collar : Collar K Q := ⟨F.halfTube, F.isOpenEmbedding_halfTube, by
  rw [← isOpen_compl_iff, show (range (F.halfTube ∘ zeroSection))ᶜ =
      _ from (ext fun x => (F.i_range x).symm)]
  exact F.i_emb.isOpen_range⟩

-- Smooth the body direct.
variable {T : OpenManifold n} (F : OneSidedRegion T.X Q)

def manifold (B : SmoothStructure M (n+1)) (D : (T.atlas.prod bandAtlas).LocalDiffeo B F.tube) :
    CollaredManifold Q T := by
  let I : Patch Q (n+1) := ⟨⟨F.inside, B.restrict F.inside⟩, F.i, F.i_emb⟩
  refine ⟨F.collar, I, F.i_range, ?_⟩
  let k := I.pull F.collar.inside fun x => (F.i_range _).2 (F.collar.inside_away x)
  have E := SmoothStructure.LocalDiffeo.comp (localDiffeo_positiveSide T.atlas) D
  change (T.atlas.prod unitIntervalAtlas).LocalDiffeo (B.restrict F.inside) k
  have k' : Subtype.val ∘ k = F.tube ∘ positiveSide := funext fun x =>
    congrArg Subtype.val (I.map_pull (fun x => (F.i_range _).2 (F.collar.inside_away x)) x)
  intro x; apply SmoothStructure.cancel_left (B := B.restrict F.inside) (SmoothStructure.localDiffeoAt_inclusion (A := B) _ (k x)) Subtype.val_injective
  rw [k']; exact E x

end OneSidedRegion
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable {X Y M N : Type} [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace M] [TopologicalSpace N] {u : Set N} {f : X → N} {g : Y → M} {s : Y × Band → X}
namespace OneSidedRegion

structure Pullback (V : OneSidedRegion M u) (f : X → N) (g : Y → M) (s : Y × Band → X) : Prop where
  open_ambient : IsOpenEmbedding f
  open_boundary : IsOpenEmbedding g
  map_tube : ∀ a t, f (s (a, t)) = V.tube (g a, t)
  covers_boundary a : V.tube (a, 0) ∈ range f → a ∈ range g

namespace Pullback
variable {V : OneSidedRegion M u} (P : V.Pullback f g s)
include P
lemma mem_iff (a t) : s (a, t) ∈ f ⁻¹' u ↔ 0 ≤ t.val := by
  rw [mem_preimage, P.map_tube]; exact V.mem_iff _ _

lemma mem_inside_iff (x : X) : f x ∈ V.inside ↔ f x ∈ u ∧ x ∉ range (fun a => s (a, 0)) := by
  apply and_congr_right; intro h
  apply not_congr; constructor
  · rintro ⟨v, E⟩; obtain ⟨z, rfl⟩ := P.covers_boundary v ⟨_, E.symm⟩; exact ⟨z, P.open_ambient.injective ((P.map_tube ..).trans E)⟩
  rintro ⟨v, rfl⟩; exact ⟨_, (P.map_tube ..).symm⟩

def region : OneSidedRegion Y (f ⁻¹' u) := by
  have h : IsOpenEmbedding (f ∘ s) := by rw [show f ∘ s = V.tube ∘ Prod.map g id from funext fun x => P.map_tube ..]; exact V.open_emb.comp (P.open_boundary.prodMap IsOpenEmbedding.id)
  refine ⟨s, IsOpenEmbedding.of_comp_iff _ P.open_ambient |>.mp h, P.mem_iff, ?_⟩
  rw [show f ⁻¹' u \ _ = f ⁻¹' V.inside.1 from ext fun x => (P.mem_inside_iff x).symm]; exact V.isOpen_inside.preimage P.open_ambient.continuous

def project (_ : V.Pullback f g s) (x : f ⁻¹' u) : u := ⟨f x.val, x.2⟩

lemma mem_range_project (x : u) : x ∈ range P.project ↔ x.val ∈ range f := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨_, rfl⟩
  rintro ⟨v, e⟩; exact ⟨⟨v, show f v ∈ u from e.symm ▸ x.2⟩, Subtype.ext e⟩

lemma isOpenEmbedding_project : IsOpenEmbedding P.project := by
  have k : IsEmbedding (Subtype.val ∘ P.project) := P.open_ambient.1.comp IsEmbedding.subtypeVal
  refine ⟨IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.mp k, ?_⟩
  rw [show range P.project = Subtype.val ⁻¹' range f from ext P.mem_range_project]; exact P.open_ambient.isOpen_range.preimage continuous_subtype_val

lemma isClosedEmbedding_project (h : IsClosed (Subtype.val ⁻¹' range f : Set u)) :
    IsClosedEmbedding P.project := by
  refine ⟨P.isOpenEmbedding_project.1, ?_⟩; rw [show range P.project = Subtype.val ⁻¹' range f from ext P.mem_range_project]; exact h

lemma map_halfTube (x) : P.project (P.region.halfTube x) = V.halfTube (Prod.map g id x) :=
  Subtype.ext (P.map_tube ..)

variable {n d : ℕ} {A : SmoothStructure X n} {B : SmoothStructure N n} {V' : SmoothStructure Y d}
  {U' : SmoothStructure M d}

lemma tube_local (l : A.LocalDiffeo B f) (k : V'.LocalDiffeo U' g)
    (W : (U'.prod bandAtlas).LocalDiffeo B V.tube) :
    (V'.prod bandAtlas).LocalDiffeo A s := by
  intro x; apply SmoothStructure.cancel_left (l (s x)) P.open_ambient.injective
  rw [show f ∘ s = V.tube ∘ Prod.map g id from funext fun x => P.map_tube ..]; exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod k bandAtlas.id_local) W x

def innerMap (x : P.region.inside) : V.inside := ⟨f x.val, (P.mem_inside_iff _).mpr x.2⟩

lemma innerMap_local (l : A.LocalDiffeo B f) :
    (A.restrict P.region.inside).LocalDiffeo (B.restrict V.inside) P.innerMap := fun x =>
  SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion (A := B) V.inside _)
    Subtype.val_injective
    (SmoothStructure.LocalDiffeoAt.comp (SmoothStructure.localDiffeoAt_inclusion
          (A := A) P.region.inside x) (l x.val))

end Pullback
end OneSidedRegion
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing.TransverseCut

open Set Function Filter _root_.Topology _root_.Manifold TopologicalSpace
open scoped ContDiff
noncomputable section

variable {n : ℕ}
 {W B C X : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C]
 [TopologicalSpace W] {K : OpenManifold n} {J : OpenManifold (n+1)}

/-- Input data for proper cut recognizing theorem. -/
structure Partition (P : CollaredManifold W J) (r : CollaredManifold X K) (b : CollaredManifold B K)
    (c : CollaredManifold C K) where
 -- Closed partition of W.
 left : Set W
 right : Set W
 closed_left : IsClosed left
 closed_right : IsClosed right
 cover : left ∪ right = univ
 -- Slit of the boundary of W.
 boundaryGluing : CollarGluing b.collar c.collar J.X
 smooth_boundary : boundaryGluing.Smooth J.atlas
 -- Transverse thickening of X in W.
 tube : X × Band → W
 tube_open : IsOpenEmbedding tube
 joint : left ∩ right = range (fun x => tube (x, 0))
 tube_left : ∀ x t, tube (x, t) ∈ left ↔ (t : ℝ) ≤ 0
 tube_right : ∀ x t, tube (x, t) ∈ right ↔ 0 ≤ (t : ℝ)

 west : ∀ y v, P.collar.map (y, v) ∈ left ↔ y ∈ range boundaryGluing.i
 east : ∀ y v, P.collar.map (y, v) ∈ right ↔ y ∈ range boundaryGluing.j

 overlap_iff : ∀ x t s u, tube (x, t) = P.collar.map (s, u) ↔ ∃ a, s = boundaryGluing.tube (a, t) ∧ r.collar.map (a, u) = x

 innerTube : r.inner.domain.X × Band → P.inner.domain.X
 innerTube_local : (r.inner.domain.atlas.prod bandAtlas).LocalDiffeo P.inner.domain.atlas innerTube
 map_innerTube : ∀ x t, P.inner.f (innerTube (x, t)) = tube (r.inner.f x, t)
namespace Partition
variable {P : CollaredManifold W J} {r : CollaredManifold X K} {b : CollaredManifold B K}
  {c : CollaredManifold C K} (D : Partition P r b c)

def rev : Partition P r c b where
 left := D.right
 right := D.left
 closed_left := D.closed_right
 closed_right := D.closed_left
 cover := (union_comm ..).trans D.cover
 boundaryGluing := D.boundaryGluing.swap
 smooth_boundary := D.smooth_boundary.flip
 tube := D.tube ∘ Prod.map id Band.reflect
 tube_open := D.tube_open.comp (IsOpenEmbedding.id.prodMap Band.reflect.isOpenEmbedding)
 joint := by
   rw [inter_comm, D.joint]
   congr 1; ext x; change D.tube (x, 0) = D.tube (x, Band.reflect 0) ; erw [show (Band.reflect 0) = (0 : Band) from Band.neg_zero]

 tube_left x t := by simpa [Function.comp_def,Band.reflect,intoL] using D.tube_right x (Band.reflect t)
 tube_right x t := by simpa [Function.comp_def,Band.reflect] using D.tube_left x (Band.reflect t)
 west := D.east
 east := D.west
 overlap_iff := fun x t s u => (D.overlap_iff x (Band.reflect t) s u).trans (exists_congr fun a => and_congr (by rw [CollarGluing.tube_swap]) .rfl)
 innerTube := D.innerTube ∘ Prod.map id Band.reflect
 innerTube_local := SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod r.inner.domain.atlas.id_local reflection.isLocalDiffeomorph) D.innerTube_local
 map_innerTube x t := D.map_innerTube x _

def negTube (x : X × Half) := D.tube (intoL x)

def leftTube (x : X×Half) : D.left := ⟨D.negTube x, (D.tube_left ..).2 (neg_nonpos.mpr x.2.2.1)⟩

lemma negTube_zero (x : X) : D.negTube (x, 0) = D.tube (x, 0) :=
  congrArg D.tube (Prod.ext rfl Band.neg_zero)

lemma range_leftTube : range D.leftTube = Subtype.val ⁻¹' range D.tube := by
  ext x; constructor
  · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
  rintro ⟨⟨y, t⟩, hx⟩
  have h := (D.tube_left y t).1 (hx.symm ▸ x.property)
  let s : Half := ⟨-t.val, neg_nonneg.mpr h, by linarith only [t.property.1]⟩
  have l : Band.neg s = t := Subtype.ext (neg_neg _)
  exact ⟨(y, s), Subtype.ext (show D.tube (intoL (y, s)) =
        x.val from (congrArg D.tube (show intoL (y, s) = (y, t) from Prod.ext rfl l)).trans hx)⟩

lemma mem_leftSeam (x : D.left) : x ∈ range (D.leftTube ∘ zeroSection) ↔ x.val ∈ D.right := by
 constructor
 · rintro ⟨w, rfl⟩
   change D.negTube (w, 0) ∈ _; rw [D.negTube_zero]; exact (D.tube_right ..).2 (le_refl _)
 intro h
 obtain ⟨p, hp⟩ := D.joint ▸ (show x.val ∈ D.left∩D.right from ⟨x.property, h⟩)
 exact ⟨p, Subtype.ext ((D.negTube_zero _).trans hp)⟩

def red : Collar X D.left where
 map := D.leftTube
 emb := ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
   (D.tube_open.isEmbedding.comp bandPushout.closed_left.isEmbedding), D.range_leftTube ▸ D.tube_open.isOpen_range.preimage continuous_subtype_val⟩
 closed := by
   rw [show range (D.leftTube ∘ zeroSection) = Subtype.val ⁻¹' D.right from Set.ext D.mem_leftSeam]
   exact D.closed_right.preimage continuous_subtype_val

lemma red_apply (x : X) (t : Half) : ((D.red.map (x, t)) : W) = D.tube (x, Band.neg t) := rfl

def outerTube (x : B×Half) : D.left :=
  ⟨P.collar.map (D.boundaryGluing.i x.1, x.2), (D.west ..).2 (mem_range_self _)⟩

lemma range_outerTube : range D.outerTube = Subtype.val ⁻¹' range P.collar.map := by
 ext x; constructor
 · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
 rintro ⟨⟨s, t⟩, h⟩
 obtain ⟨y, rfl⟩ := (D.west ..).1 (h.symm ▸ x.property)
 exact ⟨(y, t), Subtype.ext h⟩

lemma mem_outerSeam (x : D.left) :
    x ∈ range (D.outerTube ∘ zeroSection) ↔ x.val ∈ range P.collar.boundary := by
 constructor
 · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
 rintro ⟨p, h⟩
 obtain ⟨p, rfl⟩ := (D.west p 0).1 (show P.collar.boundary p ∈ D.left from h.symm ▸ x.property)
 exact ⟨p, Subtype.ext h⟩

def blue : Collar B D.left where
 map := D.outerTube
 emb := ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp (P.collar.emb.isEmbedding.comp
   (D.boundaryGluing.pushout.closed_left.isEmbedding.prodMap IsEmbedding.id)), D.range_outerTube ▸ P.collar.emb.isOpen_range.preimage continuous_subtype_val⟩
 closed := by
   rw [show range (D.outerTube ∘ zeroSection) = Subtype.val ⁻¹' range P.collar.boundary from Set.ext
       D.mem_outerSeam]
   exact P.collar.closed.preimage continuous_subtype_val

lemma blue_apply (y : B) (t : Half) :
    ((D.blue.map (y, t)) : W) = P.collar.map (D.boundaryGluing.i y, t) := rfl

def collars : CornerCollars D.left r.collar b.collar where
 red := D.red
 blue := D.blue
 overlap_iff x y t u := by
   rw [Subtype.ext_iff, D.red_apply, D.blue_apply, D.overlap_iff]
   refine exists_congr fun a => ?_
   rw [CollarGluing.tube_neg]
   simp only [D.boundaryGluing.pushout.closed_left.injective.eq_iff]
   constructor
   · rintro ⟨m, n⟩; exact ⟨n, m.symm⟩
   rintro ⟨m, n⟩; exact ⟨n.symm, m⟩

lemma inner_mem_iff (v : P.inner.domain.X) :
    P.inner.f v ∈ D.left ∧ P.inner.f v ∉ D.right ↔ P.inner.f v ∉ D.right := by
 rw [and_iff_right_iff_imp]; intro h
 exact ((show _ ∈ D.left ∪ D.right from D.cover.symm ▸ mem_univ _)).resolve_right h

def inside : Opens P.inner.domain.X :=
  ⟨P.inner.f ⁻¹' D.rightᶜ, D.closed_right.isOpen_compl.preimage P.inner.open_emb.continuous⟩

def into (x : D.inside) : D.left := ⟨P.inner.f x.val, ((D.inner_mem_iff _).2 x.property).1⟩

lemma into_range : range D.into = D.collars.facesᶜ := by
 ext x
 change _ ↔ ¬ _
 rw [CornerCollars.faces, mem_union]
 change x ∈ range D.into ↔ ¬ (x ∈ range (D.leftTube ∘ zeroSection) ∨ x ∈
     range (D.outerTube ∘ zeroSection))
 rw [D.mem_leftSeam, D.mem_outerSeam, not_or]
 constructor
 · rintro ⟨y, rfl⟩; exact ⟨y.property, P.inner_not_boundary y.val⟩
 rintro ⟨v, o⟩
 obtain ⟨p, hp⟩ := (P.mem_inner_iff _).2 o
 exact ⟨⟨p, (hp.symm ▸ v : P.inner.f p ∉ D.right)⟩, Subtype.ext hp⟩

def innerPatch : Patch D.left (n+2) where
 domain := P.inner.domain.restrict D.inside
 f := D.into
 open_emb := ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
   (P.inner.open_emb.isEmbedding.comp IsEmbedding.subtypeVal), D.into_range ▸ D.collars.isClosed_faces.isOpen_compl⟩

lemma mem_innerPatch (x : D.left) : x ∈ range D.innerPatch.f ↔ x ∉ D.collars.faces :=
  Set.ext_iff.mp D.into_range x

def corner : Corner D.left r b where
 toCornerCollars := D.collars
 inner := D.innerPatch
 range_iff x := D.mem_innerPatch x
 red_local := by
   let f :=
     D.innerPatch.pull D.collars.innerCollar fun x => (D.mem_innerPatch _).2
       (D.collars.innerCollar_not_faces x)
   change (r.inner.domain.atlas.prod unitIntervalAtlas).LocalDiffeo D.innerPatch.domain.atlas f
   intro x
   apply SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion
       (A := P.inner.domain.atlas) D.inside (f x)) Subtype.val_injective
   erw [show (Subtype.val : D.inside → _) ∘ f = D.innerTube ∘ negativeSide from ?_]
   · exact SmoothStructure.LocalDiffeo.comp (localDiffeo_negativeSide _) D.innerTube_local _
   funext x
   apply P.inner.open_emb.injective
   change ((D.innerPatch.f (f x)) : W) = _
   rw [show D.innerPatch.f (f x) = _ from (D.innerPatch.map_pull _ x : _ = D.collars.innerCollar x)]
   exact (D.map_innerTube ..).symm
 blue_local := by
   let f := D.innerPatch.pull D.collars.swap.innerCollar fun x => (D.mem_innerPatch _).2 (by rw[← D.collars.faces_swap]; exact D.collars.swap.innerCollar_not_faces x)
   change (b.inner.domain.atlas.prod unitIntervalAtlas).LocalDiffeo D.innerPatch.domain.atlas f
   intro x
   apply SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion
       (A := P.inner.domain.atlas) D.inside (f x)) Subtype.val_injective
   let g := P.innerCollar ∘ Prod.map (D.boundaryGluing.i ∘ b.inner.f) _root_.id
   erw [show (Subtype.val : D.inside → _) ∘ f = g from ?_]
   · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod D.smooth_boundary.red
         unitIntervalAtlas.id_local) P.innerCollar_local _
   funext x
   apply P.inner.open_emb.injective
   change ((D.innerPatch.f (f x)) : W) = _
   rw [show D.innerPatch.f (f x) = _ from (D.innerPatch.map_pull _ x : _ =
         D.collars.swap.innerCollar x)]
   exact (P.map_innerCollar ((D.boundaryGluing.i ∘ b.inner.f) x.1, x.2)).symm

lemma tube_pos (x) (t : Half) : D.tube (x, Band.pos t) = (D.rev.red.map (x, t) : W) :=
  congrArg D.tube (Prod.ext rfl (Subtype.ext ((neg_neg _).symm)))

def regluing : CornerGluing D.collars D.rev.collars W J.X where
  i := Subtype.val
  j := Subtype.val
  p := D.boundaryGluing.i
  q := D.boundaryGluing.j
  pushout := {
   closed_left := D.closed_left.isClosedEmbedding_subtypeVal
   closed_right := D.closed_right.isClosedEmbedding_subtypeVal
   onto x := ((D.cover.symm ▸ mem_univ x : x ∈ D.left ∪ D.right)).elim
      (fun h => Or.inl ⟨⟨x, h⟩, rfl⟩) fun h => Or.inr ⟨⟨x, h⟩, rfl⟩
   eq_iff x y := by
     constructor
     · intro e
       obtain ⟨s, hs⟩ :=
         D.joint ▸ (show x.val ∈ D.left∩D.right from ⟨x.property, e.symm ▸ y.property⟩)
       exact ⟨s, Subtype.ext ((D.negTube_zero _).trans hs), Subtype.ext
           ((D.tube_pos s 0).symm.trans (hs.trans e))⟩
     rintro ⟨s, rfl, rfl⟩; exact (D.negTube_zero _).trans (D.tube_pos s 0)
  }
  boundaryPushout := D.boundaryGluing.pushout

lemma boundary (x v) : D.regluing.collarMap (x, v) = P.collar.map (x, v) := by
  rcases D.boundaryGluing.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact D.regluing.collarMap_left _ _
  exact D.regluing.collarMap_right _ _

lemma regluing_tube (x t) :
    D.regluing.seamMap (L := D.corner) (R := D.rev.corner) (x, t) = D.tube (r.inner.f x, t) := by
 rcases Band.pos_or_neg t with ⟨w,rfl⟩|⟨w,rfl⟩
 · exact (D.regluing.seamMap_right (L := D.corner) (R := D.rev.corner) ..).trans
     (D.tube_pos ..).symm
 exact D.regluing.seamMap_left (L := D.corner) (R := D.rev.corner) ..

lemma boundary_local :
    (D.regluing.boundaryManifold (L := D.corner) (R := D.rev.corner)).atlas |>.LocalDiffeo J.atlas
      id := by
  intro x
  rcases (CollaredManifold.seamAtlas b c D.boundaryGluing.pushout).covers x with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · exact SmoothStructure.LocalDiffeoAt.cancel_right
      ((CollaredManifold.left_loc b c D.boundaryGluing.pushout) u) (D.smooth_boundary.red u)
  · exact SmoothStructure.LocalDiffeoAt.cancel_right
      ((CollaredManifold.right_loc b c D.boundaryGluing.pushout) u) (D.smooth_boundary.blue u)
  exact SmoothStructure.LocalDiffeoAt.cancel_right
    ((CollaredManifold.collar_loc b c D.boundaryGluing.pushout) u) (D.smooth_boundary.tube_local u)

def boundaryDiffeo :
    (D.regluing.boundaryManifold (L := D.corner) (R := D.rev.corner)).atlas.Diffeo J.atlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective D.boundary_local bijective_id

private lemma mem_reglued_inner (x : W) :
    x ∈ range (D.regluing.interiorPatch (L := D.corner) (R := D.rev.corner)).f → x ∈
      range P.inner.f := by
 intro k; erw [CornerGluing.mem_interior_iff] at k
 change x ∉ range (D.regluing.boundary.map ∘ zeroSection) at k
 rw [show D.regluing.boundary.map = P.collar.map from funext fun y => D.boundary _ _] at k
 exact (P.mem_inner_iff _).2 k

lemma mem_inner {x} (hx : x ∈ D.regluing.interiorSet) : x ∈ range P.inner.f :=
  D.mem_reglued_inner _ ⟨⟨x, hx⟩, rfl⟩

theorem regluing_preservesCollar :
    CollaredManifold.PreservesCollar (D.regluing.gluedManifold (L := D.corner) (R := D.rev.corner))
      P D.boundaryDiffeo (Homeomorph.refl W) := by
 let f := P.inner.pull (Subtype.val : D.regluing.interiorSet → W) fun x => D.mem_inner x.property
 have hf (x : D.regluing.interiorSet) : P.inner.f (f x) = x.val := P.inner.map_pull _ _
 refine CollaredManifold.PreservesCollar.certify (g := f) ?_ ?_ ?_
 · intro x t; exact D.boundary ..
 · intro x; exact P.inner.map_pull ..
 intro x
 rcases (CornerGluing.seamAtlas (L:=D.corner) (R:=D.rev.corner) D.regluing).covers x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
 · refine SmoothStructure.LocalDiffeoAt.cancel_right ((D.regluing.seamAtlas (L := D.corner)
         (R := D.rev.corner)).local_left x) ?_
   erw [show f ∘ (D.regluing.leftPatch (L := D.corner) (R := D.rev.corner)).f = Subtype.val from ?_]
   · exact SmoothStructure.localDiffeoAt_inclusion (A := P.inner.domain.atlas) D.inside x
   funext x; apply P.inner.open_emb.injective
   exact hf _
 · refine SmoothStructure.LocalDiffeoAt.cancel_right ((D.regluing.seamAtlas (L := D.corner)
         (R := D.rev.corner)).local_right x) ?_
   erw [show f ∘ (D.regluing.rightPatch (L := D.corner) (R := D.rev.corner)).f =
       Subtype.val from ?_]
   · exact SmoothStructure.localDiffeoAt_inclusion (A := P.inner.domain.atlas) D.rev.inside x
   funext x; apply P.inner.open_emb.injective
   exact hf _
 refine SmoothStructure.LocalDiffeoAt.cancel_right ((D.regluing.seamAtlas (L := D.corner)
       (R := D.rev.corner)).local_middle x) ?_
 erw [show f ∘ (D.regluing.seamPatch (L := D.corner) (R := D.rev.corner)).f = D.innerTube from ?_]
 · exact D.innerTube_local x
 funext x; apply P.inner.open_emb.injective
 exact (hf (D.regluing.seamPatch (L := D.corner) (R := D.rev.corner)|>.f x)).trans
   ((D.regluing_tube ..).trans (D.map_innerTube (show _ from x.1) x.2).symm)

end Partition

end

end OAI.Geometry.Manifold.Gluing.TransverseCut

namespace OAI.Geometry.Manifold.Gluing.SeparatingHypersurface

open Function Filter Set _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable {X Y Z W R M : Type} [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace R] [TopologicalSpace M]
 {n : ℕ}

/-- A two-sided product seam on manifold W lower level. -/
structure Partition (B : OpenManifold n) (A : SmoothStructure W (n+1)) where
 left : Set W
 right : Set W
 closed_left : IsClosed left
 closed_right : IsClosed right
 cover : left ∪ right = univ
 tube : B.X × Band → W
 open_tube : IsOpenEmbedding tube
 tube_local : (B.atlas.prod bandAtlas).LocalDiffeo A tube
 meets : left ∩ right = range (fun u => tube (u, 0))
 neg (u t) : tube (u, t) ∈ left ↔ t.val ≤ 0
 pos (u t) : tube (u, t) ∈ right ↔ 0 ≤ t.val

namespace Partition
variable {A : SmoothStructure W (n+1)} {B : OpenManifold n} (P : Partition B A)

def rev : Partition B A where
 left := P.right; right := P.left; closed_left := P.closed_right; closed_right := P.closed_left
 cover := (union_comm ..).trans P.cover
 tube := P.tube∘Prod.map id Band.reflect
 open_tube := P.open_tube.comp (IsOpenEmbedding.id.prodMap Band.reflect.isOpenEmbedding)
 tube_local := SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod B.atlas.id_local reflection.isLocalDiffeomorph) P.tube_local
 meets := by
   rw [inter_comm, P.meets]; congr 1; ext x; exact congrArg P.tube (Prod.ext rfl (Subtype.ext (show (_ : ℝ) = _ from (neg_zero (G := ℝ)).symm)))
 neg u t := by simpa [comp_def,Band.reflect] using P.pos u (Band.reflect t)
 pos u t := by simpa [comp_def,Band.reflect] using P.neg u (Band.reflect t)

def rightRegion : OneSidedRegion B.X P.right where
 tube := P.tube
 open_emb := P.open_tube
 mem_iff := P.pos
 isOpen_inside := by
   rw [← P.meets, show P.right \ (P.left ∩ P.right) = P.leftᶜ by
     ext x; constructor
     · rintro ⟨m, h⟩ t; exact h ⟨t, m⟩
     intro h; exact ⟨(show x ∈ P.left∪P.right from P.cover.symm ▸ mem_univ _).resolve_left h, fun t => h t.1⟩]
   exact P.closed_left.isOpen_compl

/-- Left/right `CollaredManifold` at collar seam. -/
def rightManifold : CollaredManifold P.right B :=
  OneSidedRegion.manifold P.rightRegion A P.tube_local

def leftManifold : CollaredManifold P.left B := P.rev.rightManifold

def gluing : CollarGluing P.leftManifold.collar P.rightManifold.collar W := by
 refine ⟨Subtype.val, Subtype.val, ?_⟩
 refine { closed_left := P.closed_left.isClosedEmbedding_subtypeVal, closed_right := P.closed_right.isClosedEmbedding_subtypeVal,
          eq_iff := fun x y => ?_, onto := fun x => ?_ }
 · constructor
   · intro e
     obtain ⟨a, ha⟩ := P.meets ▸ (show x.val ∈ P.left ∩ P.right from ⟨x.2, e.symm ▸ y.2⟩)
     refine ⟨a, Subtype.ext (Eq.trans ?_ ha), Subtype.ext (ha.trans e)⟩
     exact congrArg P.tube (Prod.ext rfl Band.neg_zero)
   rintro ⟨a, rfl, rfl⟩
   exact congrArg P.tube (Prod.ext rfl Band.neg_zero)
 exact ((show x ∈ P.left∪P.right from P.cover.symm ▸ mem_univ _)).elim
     (fun h => Or.inl ⟨⟨x, h⟩, rfl⟩) fun h => Or.inr ⟨⟨x, h⟩, rfl⟩

lemma gluing_tube (u t) : P.gluing.tube (u, t) = P.tube (u, t) := by
 rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
 · exact P.gluing.tube_pos u t
 exact P.gluing.tube_neg u t

lemma smooth : P.gluing.Smooth A where
 red := SmoothStructure.localDiffeoAt_inclusion _
 blue := SmoothStructure.localDiffeoAt_inclusion _
 tube_local := by rw [show P.gluing.tube=P.tube from funext fun ⟨x,t⟩=>P.gluing_tube x t]; exact P.tube_local

end Partition

end

end OAI.Geometry.Manifold.Gluing.SeparatingHypersurface
