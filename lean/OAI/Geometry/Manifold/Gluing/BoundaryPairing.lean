import OAI.Geometry.Manifold.Gluing.CollaredEquivalences

/-!
Identifying two disjoint collared parts of the boundary creates an interior seam and leaves the
unpaired part as boundary.
-/

/-! ## Quotients along some faces of a sewing presentation -/

namespace OAI.Geometry.Manifold.Gluing

open Set Filter TopologicalSpace _root_.Topology Function
noncomputable section
variable {T X Y Z U : Type} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace U]

structure DisjointEmbeddings (T X : Type) [TopologicalSpace T] [TopologicalSpace X] where
  p : T → X
  q : T → X
  closed_left : IsClosedEmbedding p
  closed_right : IsClosedEmbedding q
  sep : ∀ x y, p x ≠ q y

namespace DisjointEmbeddings
variable (S : DisjointEmbeddings T X)

def rev : DisjointEmbeddings T X :=
  ⟨S.q, S.p, S.closed_right, S.closed_left, fun x y => (S.sep y x).symm⟩

def seams : Set X := range S.p ∪ range S.q

def Paired (x y : X) := ∃ t, S.p t = x ∧ S.q t = y

inductive Identified : X → X → Prop
| refl (x) : Identified x x
| forward (x) : Identified (S.p x) (S.q x)
| backward (x) : Identified (S.q x) (S.p x)

lemma identified_iff (x y) : S.Identified x y ↔ x = y ∨ S.Paired x y ∨ S.Paired y x := by
  constructor
  · rintro (_|_|_)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, rfl⟩)
  rintro (rfl|⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩); exact .refl _; exact .forward _; exact .backward _

lemma identified_trans {x y z} (h : S.Identified x y) (k : S.Identified y z) :
    S.Identified x z := by
  rcases h with x|a|a
  · exact k
  · rcases (S.identified_iff ..).1 k with rfl | ⟨b,e,f⟩ | ⟨b,e,f⟩
    · exact .forward a
    · exact (S.sep b a e).elim
    obtain rfl := S.closed_right.injective f; rw [← e]; exact .refl _
  rcases (S.identified_iff ..).1 k with rfl | ⟨b,e,f⟩ | ⟨b,e,f⟩
  · exact .backward _
  · obtain rfl := S.closed_left.injective e; rw [← f]; exact .refl _
  exact (S.sep a b f.symm).elim

/-- A presentation of a space by this *compact sewing*. -/
structure IsGluing (f : X → Y) : Prop where
  quotientMap : IsQuotientMap f
  eq_iff : ∀ x y, f x = f y ↔ S.Identified x y

def setoid : Setoid X := ⟨S.Identified,.mk Identified.refl (fun x => by cases x with
  | refl => exact .refl _
  | forward => exact .backward _
  | backward => exact .forward _) (S.identified_trans)⟩

abbrev Glued := Quotient S.setoid

abbrev projection : X → S.Glued := Quotient.mk''

lemma isGluing : S.IsGluing S.projection :=
  ⟨isQuotientMap_quotient_mk', fun _ _ => ⟨Quotient.exact, fun h => Quotient.sound
        (s := S.setoid) h⟩⟩

namespace IsGluing
variable {S} {f : X → Y} (P : S.IsGluing f)
include P
lemma flip : S.rev.IsGluing f := by
  refine ⟨P.quotientMap, fun x y => ?_⟩
  rw [P.eq_iff, S.identified_iff, S.rev.identified_iff]; simp only [Paired, rev]; grind

lemma identifies (x) : f (S.p x) = f (S.q x) := (P.eq_iff ..).2 (.forward x)

lemma injective_off_seam {x y : X} (h : x ∉ S.seams) (e : f x = f y) : x = y := by
  rcases (S.identified_iff ..).1 ((P.eq_iff ..).1 e) with e|⟨b,rfl,rfl⟩|⟨b,rfl,rfl⟩
  · exact e
  · exact (h (Or.inl (mem_range_self _))).elim
  exact (h (Or.inr (mem_range_self _))).elim

lemma preimage_image (U : Set X) : f ⁻¹' (f '' U) =
    U ∪ S.p '' (S.q ⁻¹' U) ∪ S.q '' (S.p ⁻¹' U) := by
  ext x; constructor
  · rintro ⟨w,I,e⟩; rcases (S.identified_iff ..).1 ((P.eq_iff ..).1 e.symm) with rfl|⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩
    exact Or.inl (Or.inl I); exact Or.inl (Or.inr ⟨z, I, rfl⟩); exact Or.inr ⟨z, I, rfl⟩
  rintro ((H|⟨z,H,rfl⟩)|⟨z,H,rfl⟩)
  exact ⟨x, H, rfl⟩; exact ⟨_, H, (P.identifies z).symm⟩; exact ⟨_, H, P.identifies z⟩

lemma closed : IsClosedMap f := by
  intro s h; apply ((isQuotientMap_iff_isClosed.mp P.quotientMap).2 _).2
  rw [P.preimage_image]
  exact (h.union (S.closed_left.isClosedMap _ (h.preimage S.closed_right.continuous))).union
    (S.closed_right.isClosedMap _ (h.preimage S.closed_left.continuous))

lemma proper : IsProperMap f := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨P.quotientMap.continuous, P.closed,
      fun y => Set.Finite.isCompact ?_⟩
  obtain ⟨y, rfl⟩ := P.quotientMap.surjective y
  rw [← image_singleton, P.preimage_image]
  exact ((finite_singleton _).union (((finite_singleton _).preimage
          (S.closed_right.injective.injOn)).image _)).union
    (((finite_singleton _).preimage (S.closed_left.injective.injOn)).image _)

theorem hausdorff [T2Space X] : T2Space Y := by
  have := S.closed_left.isEmbedding.t2Space
  let i := Prod.map f f
  have e : IsProperMap i := P.proper.prodMap P.proper
  have k := (isQuotientMap_iff_isClosed.mp (e.isClosedMap.isQuotientMap e.continuous
    (Surjective.prodMap P.quotientMap.surjective P.quotientMap.surjective))).2
  apply t2_iff_isClosed_diagonal.mpr; apply (k _).2
  rw [show i ⁻¹' (diagonal Y) = diagonal X ∪
      (Prod.map S.p S.q '' (diagonal T) ∪ Prod.map S.q S.p '' (diagonal T)) by
    ext ⟨x, y⟩; change f x = f y ↔ _; rw [P.eq_iff, S.identified_iff]; constructor
    · rintro (rfl|⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨(z, z), rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨(z, z), rfl, rfl⟩)
    rintro ((h : x = y)|⟨⟨s,t⟩,(u : s = t),e⟩|⟨⟨s,t⟩,(u : s = t),e⟩)
    · exact Or.inl h
    · subst t; exact Or.inr (Or.inl ⟨s, Prod.mk.inj e⟩)
    subst t; exact Or.inr (Or.inr ⟨s, (Prod.mk.inj e).symm⟩)]
  exact isClosed_diagonal.union (((S.closed_left.prodMap S.closed_right).isClosedMap _
        isClosed_diagonal).union
    ((S.closed_right.prodMap S.closed_left).isClosedMap _ isClosed_diagonal))

theorem compact [CompactSpace X] : CompactSpace Y :=
  ⟨P.quotientMap.surjective.range_eq ▸ isCompact_range P.quotientMap.continuous⟩

lemma isOpen_iff (V : Set Y) : IsOpen V ↔ IsOpen (f ⁻¹' V) := by
  rw [← isClosed_compl_iff, (isQuotientMap_iff_isClosed.mp P.quotientMap).2]
  simp only [preimage_compl, isClosed_compl_iff]

theorem isOpenEmbedding_off_seam {g : Z → X} (e : IsOpenEmbedding g) (h : ∀ x, g x ∉ S.seams) :
    IsOpenEmbedding (f ∘ g) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (P.quotientMap.continuous.comp e.continuous)
    (fun {x y} k => e.injective (P.injective_off_seam (h x) k)) ?_
  intro V hv; apply (P.isOpen_iff _).2
  rw [show f ⁻¹' ((f ∘ g) '' V) = g '' V by
    ext x; constructor
    · rintro ⟨y, H, k⟩; exact ⟨y, H, P.injective_off_seam (h y) k⟩
    · rintro ⟨y, H, rfl⟩; exact ⟨_, H, rfl⟩]; exact e.isOpenMap _ hv

end IsGluing

instance [CompactSpace X] : CompactSpace S.Glued := S.isGluing.compact

instance [T2Space X] : T2Space S.Glued := S.isGluing.hausdorff

end DisjointEmbeddings
end

end OAI.Geometry.Manifold.Gluing

/-! A collared sewing of paired slots (still allow disconnected edge space T). -/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Filter Function
noncomputable section
variable {T X Y Z W : Type} [TopologicalSpace T] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

structure DisjointCollars (T X : Type) [TopologicalSpace T] [TopologicalSpace X] where
  a : Collar T X
  b : Collar T X
  disjoint : ∀ x y, a.map x ≠ b.map y

namespace DisjointCollars
variable (L : DisjointCollars T X)

def embeddings : DisjointEmbeddings T X :=
  ⟨L.a.boundary, L.b.boundary, L.a.isClosedEmbedding_boundary, L.b.isClosedEmbedding_boundary,
      fun _ _ => L.disjoint _ _⟩

def rev : DisjointCollars T X := ⟨L.b, L.a, fun _ _ => (L.disjoint _ _).symm⟩

lemma right_ne_left_boundary (x y) : L.b.map x ≠ L.embeddings.p y := (L.disjoint _ _).symm

variable {f : X → Y} (P : L.embeddings.IsGluing f)
include P

def tube {f : X → Y} (L : DisjointCollars T X) := bandPushout.desc (f ∘ L.a.map) (f ∘ L.b.map)

omit P [TopologicalSpace Y] in
lemma neg (x : T × Half) : L.tube (f := f) (intoL x) = f (L.a.map x) := bandPushout.desc_left x

lemma pos (x : T × Half) : L.tube (f := f) (intoR x) = f (L.b.map x) :=
  bandPushout.desc_right P.identifies x

theorem left_injective : Injective (f ∘ L.a.map) := by
  intro x y h
  rcases (L.embeddings.identified_iff (L.a.map x) (L.a.map y)).1 ((P.eq_iff ..).1 h) with e|⟨t,-,e⟩|⟨t,-,e⟩
  exact L.a.emb.injective e; exact (L.disjoint y _ e.symm).elim; exact (L.disjoint x _ e.symm).elim

-- Neck separates the parts of the collar matches.
theorem agree_on_seam {x y : T × Half} (h : f (L.a.map x) = f (L.b.map y)) : intoL x = intoR y := by
  rcases (L.embeddings.identified_iff ..).1 ((P.eq_iff ..).1 h) with e|⟨t,i,j⟩|⟨t,i,j⟩
  exact (L.disjoint _ _ e).elim
  apply (bandPushout.eq_iff ..).2; exact ⟨t, L.a.emb.injective i, L.b.emb.injective j⟩
  exact (L.right_ne_left_boundary y t i.symm).elim

theorem tube_injective : Injective (L.tube (f := f)) := by
  intro x y h; rcases bandPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases bandPushout.onto y with ⟨y,rfl⟩|⟨y,rfl⟩ <;> simp only [L.neg,L.pos P] at h
  · exact congrArg intoL (L.left_injective P h)
  · exact L.agree_on_seam P h
  · exact (L.agree_on_seam P h.symm).symm
  exact congrArg intoR (L.rev.left_injective P.flip h)

lemma fiber_left (u x) (h : f (L.a.map u) = f x) :
    (L.a.map u = x) ∨ ∃ v, L.b.map v = x ∧ intoL u = intoR v := by
  rcases (L.embeddings.identified_iff ..).1 ((P.eq_iff ..).1 h) with e|⟨t,i,j⟩|⟨t,i,j⟩
  · exact Or.inl e
  · exact Or.inr ⟨(t, 0), j, L.agree_on_seam P (h.trans (congrArg f j.symm))⟩
  exact (L.disjoint _ _ j.symm).elim

theorem preimage_tube_image (U : Set (T × Band)) :
    f ⁻¹' (L.tube (f := f) '' U) = L.a.map '' (intoL ⁻¹' U) ∪ L.b.map '' (intoR ⁻¹' U) := by
  ext x; constructor
  · rintro ⟨v,H,e⟩; rcases bandPushout.onto v with ⟨v,rfl⟩|⟨v,rfl⟩
    · rw [L.neg] at e
      rcases L.fiber_left P v x e with h|⟨w,h,k⟩
      exact Or.inl ⟨v, H, h⟩; exact Or.inr ⟨w, (k ▸ H : intoR w ∈ U), h⟩
    rw [L.pos P] at e
    rcases L.rev.fiber_left P.flip v x e with h|⟨w,h,-⟩
    exact Or.inr ⟨v, H, h⟩
    have i : intoL w = intoR v := L.agree_on_seam P ((congrArg f h).trans e.symm)
    exact Or.inl ⟨w, (i.symm ▸ H : intoL w ∈ U), h⟩
  rintro (⟨v,H,rfl⟩|⟨v,H,rfl⟩)
  · exact ⟨_, H, L.neg v⟩
  exact ⟨_, H, L.pos P v⟩

lemma tube_zero (x) : L.tube (f := f) (x, 0) = f (L.embeddings.p x) :=
  (L.pos P (x, 0)).trans (P.identifies _).symm

theorem isOpenEmbedding_tube : IsOpenEmbedding (L.tube (f := f)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (bandPushout.continuous_iff.2 ?_)
    (L.tube_injective P) ?_
  ·
    rw [show L.tube (f := f) ∘ intoL = f ∘ L.a.map from funext (L.neg),
      show L.tube (f := f) ∘ intoR = f ∘ L.b.map from funext (L.pos P)]
    exact ⟨P.quotientMap.continuous.comp L.a.emb.continuous,
        P.quotientMap.continuous.comp L.b.emb.continuous⟩
  · intro U h; rw [P.isOpen_iff, L.preimage_tube_image P]
    exact (L.a.emb.isOpenMap _ (h.preimage bandPushout.closed_left.continuous)).union
      (L.b.emb.isOpenMap _ (h.preimage bandPushout.closed_right.continuous))

end DisjointCollars
end

end OAI.Geometry.Manifold.Gluing

/-! ## The legs of a face seam assembly -/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Filter Function _root_.Manifold
open scoped ContDiff
noncomputable section
variable {n : ℕ}

/-- Boundary-coordinate decomposition. -/
structure BoundaryPairing (R T E : OpenManifold n) where
  f : (T.atlas.sum (T.atlas.sum E.atlas)).Diffeo R.atlas

variable {R T E : OpenManifold n} {M : Type} [TopologicalSpace M]
namespace BoundaryPairing
variable (B : BoundaryPairing R T E)
open Sum (inl inr)

def left (x : T.X) := B.f (inl x)

def right (x : T.X) := B.f (inr (inl x))

def free (x : E.X) := B.f (inr (inr x))

lemma left_local : T.atlas.LocalDiffeo R.atlas B.left :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl T.atlas (T.atlas.sum E.atlas))
    B.f.isLocalDiffeomorph

lemma right_local : T.atlas.LocalDiffeo R.atlas B.right :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.localDiffeo_inl T.atlas E.atlas) (SmoothStructure.localDiffeo_inr T.atlas
        (T.atlas.sum E.atlas))) B.f.isLocalDiffeomorph

lemma free_local : E.atlas.LocalDiffeo R.atlas B.free :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.localDiffeo_inr T.atlas E.atlas) (SmoothStructure.localDiffeo_inr T.atlas
        (T.atlas.sum E.atlas))) B.f.isLocalDiffeomorph

lemma closed_left : IsClosedEmbedding B.left :=
  B.f.toHomeomorph.isClosedEmbedding.comp IsClosedEmbedding.inl

lemma closed_right : IsClosedEmbedding B.right :=
  B.f.toHomeomorph.isClosedEmbedding.comp (IsClosedEmbedding.inr.comp IsClosedEmbedding.inl)

lemma closed_free : IsClosedEmbedding B.free :=
  B.f.toHomeomorph.isClosedEmbedding.comp (IsClosedEmbedding.inr.comp IsClosedEmbedding.inr)

lemma left_ne_right (x y) : B.left x ≠ B.right y := fun e => Sum.inl_ne_inr (B.f.injective e)

lemma left_ne_free (x y) : B.left x ≠ B.free y := fun e => Sum.inl_ne_inr (B.f.injective e)

lemma right_ne_free (x y) : B.right x ≠ B.free y :=
  fun e => Sum.inl_ne_inr (Sum.inr_injective (B.f.injective e))

lemma covers (x : R.X) : x ∈ range B.left ∨ x ∈ range B.right ∨ x ∈ range B.free := by
  obtain ⟨i|(i|i),rfl⟩ := B.f.surjective x
  · exact Or.inl (mem_range_self i)
  · exact Or.inr (Or.inl (mem_range_self i))
  exact Or.inr (Or.inr (mem_range_self i))

def ofEmbeddings (p q : T.X → R.X) (r : E.X → R.X) (hp : T.atlas.LocalDiffeo R.atlas p)
    (hq : T.atlas.LocalDiffeo R.atlas q)
    (hr : E.atlas.LocalDiffeo R.atlas r) (P : Injective p) (Q : Injective q) (U : Injective r)
    (pq : ∀ x y, p x ≠ q y) (pr : ∀ x y, p x ≠ r y) (qr : ∀ x y, q x ≠ r y)
    (all : ∀ z, z ∈ range p ∨ z ∈ range q ∨ z ∈ range r) : BoundaryPairing R T E := by
  let f := Sum.elim p (Sum.elim q r)
  have h : Bijective f := by
    constructor
    · rintro (x|(x|x)) (y|(y|y)) e
      · exact congrArg _ (P e)
      · exact (pq _ _ e).elim
      · exact (pr _ _ e).elim
      · exact (pq _ _ e.symm).elim
      · exact congrArg (inr ∘ inl) (Q e)
      · exact (qr _ _ e).elim
      · exact (pr _ _ e.symm).elim
      · exact (qr _ _ e.symm).elim
      exact congrArg (inr ∘ inr) (U e)
    · intro z; rcases all z with ⟨a,e⟩|⟨a,e⟩|⟨a,e⟩
      exact ⟨inl a, e⟩; exact ⟨inr (inl a), e⟩; exact ⟨inr (inr a), e⟩
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective (SmoothStructure.localDiffeo_of_sum T.atlas
        (T.atlas.sum E.atlas) R.atlas (f := f) hp (SmoothStructure.localDiffeo_of_sum T.atlas
          E.atlas R.atlas hq hr)) h⟩

variable (L : CollaredManifold M R)

def restrictCollar (P : CollaredManifold M R) (f : T.X → R.X) (r : IsClosedEmbedding f)
    (h : T.atlas.LocalDiffeo R.atlas f) :
    Collar T.X M where
  map := P.collar.map ∘ Prod.map f id
  emb := P.collar.emb.comp ((SmoothStructure.LocalDiffeo.isOpenEmbedding h r.injective).prodMap IsOpenEmbedding.id)
  closed := (P.collar.isClosedEmbedding_boundary.comp r).isClosed_range

def collars : DisjointCollars T.X M where
  a := restrictCollar L B.left B.closed_left B.left_local
  b := restrictCollar L B.right B.closed_right B.right_local
  disjoint x y e := B.left_ne_right x.1 y.1 (congrArg Prod.fst (L.collar.emb.injective e))

def freeCollar : Collar E.X M := restrictCollar L B.free B.closed_free B.free_local

lemma freeCollar_not_seams (x : E.X × Half) :
    (B.freeCollar L).map x ∉ (B.collars L).embeddings.seams := by
  rintro (⟨y,e⟩|⟨y,e⟩)
  exact B.left_ne_free _ _ (congrArg Prod.fst (L.collar.emb.injective e))
  exact B.right_ne_free _ _ (congrArg Prod.fst (L.collar.emb.injective e))

lemma inner_not_seams (x : L.inner.domain.X) : L.inner.f x ∉ (B.collars L).embeddings.seams := by
  rintro (⟨u,H⟩|⟨u,H⟩)
  exact L.inner_not_boundary x ⟨_, H⟩; exact L.inner_not_boundary x ⟨_, H⟩

end BoundaryPairing
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Function _root_.Manifold
open scoped ContDiff
noncomputable section
variable {M X Y : Type} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} {R T E : OpenManifold n} (L : CollaredManifold M R)
namespace BoundaryPairing
variable (B : BoundaryPairing R T E)
-- Inherited atlas witness.
structure SmoothGluing (N : CollaredManifold X E) (f : M → X) where
  model : (B.collars L).embeddings.IsGluing f
  map_freeCollar : ∀ x, N.collar.map x = f ((B.freeCollar L).map x)
  innerMap : L.inner.domain.X → N.inner.domain.X
  tube : T.X × Band → N.inner.domain.X
  map_innerMap : ∀ x, N.inner.f (innerMap x) = f (L.inner.f x)
  map_tube : ∀ x, N.inner.f (tube x) = (B.collars L).tube (f := f) x
  innerMap_local : L.inner.domain.atlas.LocalDiffeo N.inner.domain.atlas innerMap
  tube_local : (T.atlas.prod bandAtlas).LocalDiffeo N.inner.domain.atlas tube

variable {L B} {N : CollaredManifold X E} {f : M → X}

private lemma gluing_covers (P : (B.collars L).embeddings.IsGluing f) (x : X)
    (K : x ∉ range (f ∘ (B.freeCollar L).boundary)) :
    x ∈ range (f ∘ L.inner.f) ∨ x ∈ range ((B.collars L).tube (f := f)) := by
  obtain ⟨u,rfl⟩ := P.quotientMap.surjective x; rcases L.inner_or_boundary u with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact Or.inl (mem_range_self t)
  rcases B.covers t with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  exact Or.inr ⟨_, (B.collars L).tube_zero P t⟩; exact Or.inr ⟨_, ((B.collars L).tube_zero P t).trans (P.identifies _)⟩
  exact (K ⟨_, rfl⟩).elim

namespace SmoothGluing
variable (C : B.SmoothGluing L N f)
include C
lemma map_free_boundary (x) : N.collar.boundary x = f (L.collar.boundary (B.free x)) :=
  C.map_freeCollar (x, 0)

theorem covered (x : N.inner.domain.X) : x ∈ range C.innerMap ∨ x ∈ range C.tube := by
  have h : N.collar.boundary = f ∘ (B.freeCollar L).boundary := funext C.map_free_boundary
  rcases gluing_covers C.model (N.inner.f x) (h ▸ N.inner_not_boundary x) with ⟨y,e⟩|⟨y,e⟩
  exact Or.inl ⟨_, N.inner.open_emb.injective ((C.map_innerMap y).trans e)⟩
  exact Or.inr ⟨_, N.inner.open_emb.injective ((C.map_tube y).trans e)⟩

end SmoothGluing

variable (B L) (P : (B.collars L).embeddings.IsGluing f)

def gluedCollar : Collar E.X X where
  map := f ∘ (B.freeCollar L).map
  emb := P.isOpenEmbedding_off_seam (B.freeCollar L).emb (B.freeCollar_not_seams L)
  closed := by
    change IsClosed (range (f ∘ (B.freeCollar L).boundary)); rw [range_comp]; exact P.closed _ (B.freeCollar L).closed

def gluedInterior : Opens X :=
  ⟨(range (B.gluedCollar L P).boundary)ᶜ, (B.gluedCollar L P).closed.isOpen_compl⟩

lemma mem_gluedInterior (x : M) :
    f x ∈ B.gluedInterior L P ↔ x ∉ range (B.freeCollar L).boundary := by
  change f x ∉ range (f ∘ (B.freeCollar L).boundary) ↔ _
  apply not_congr; constructor
  · rintro ⟨w, e⟩; exact ⟨w, P.injective_off_seam (B.freeCollar_not_seams L (w, 0)) e⟩
  rintro ⟨w, rfl⟩; exact mem_range_self w

lemma inner_mem_gluedInterior (x : L.inner.domain.X) : f (L.inner.f x) ∈ B.gluedInterior L P :=
  (B.mem_gluedInterior L P _).2 (by
  rintro ⟨w, h⟩; exact L.inner_not_boundary x ⟨B.free w, h⟩)

lemma tube_mem_gluedInterior (x : T.X × Band) :
    (B.collars L).tube (f := f) x ∈ B.gluedInterior L P := by
  rcases bandPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [DisjointCollars.neg]; apply (B.mem_gluedInterior L P _).2
    rintro ⟨y, h⟩; exact B.left_ne_free x.1 y (congrArg Prod.fst (L.collar.emb.injective h.symm))
  · rw [DisjointCollars.pos _ P]; apply (B.mem_gluedInterior L P _).2
    rintro ⟨y, h⟩; exact B.right_ne_free x.1 y (congrArg Prod.fst (L.collar.emb.injective h.symm))

def innerPatch : Patch (B.gluedInterior L P) (n+1) :=
  (Patch.mk L.inner.domain (f ∘ L.inner.f) (P.isOpenEmbedding_off_seam L.inner.open_emb
        (B.inner_not_seams L))).restrict (B.gluedInterior L P)
    (by rintro x ⟨a, rfl⟩; exact B.inner_mem_gluedInterior L P _)

def tubePatch : Patch (B.gluedInterior L P) (n+1) :=
  (Patch.mk (T.prod openBand) ((B.collars L).tube (f := f))
  ((B.collars L).isOpenEmbedding_tube P)).restrict (B.gluedInterior L P) (by rintro x ⟨a,rfl⟩; exact B.tube_mem_gluedInterior L P _)

lemma patches_compatible : (B.tubePatch L P).Compatible (B.innerPatch L P) := by
  intro x y h
  have N (u t) :
      (B.tubePatch L P).f (negativeSide (u, t)) = (B.innerPatch L P).f
        (L.innerCollar (B.left u, t)) := by
    apply Subtype.ext
    exact (((B.collars L).neg (u, toHalf t))).trans (congrArg f (L.map_innerCollar (B.left u,
            t))).symm
  have S (u t) :
      (B.tubePatch L P).f (positiveSide (u, t)) = (B.innerPatch L P).f
        (L.innerCollar (B.right u, t)) := by
    apply Subtype.ext
    exact (((B.collars L).pos P (u, toHalf t))).trans
      (congrArg f (L.map_innerCollar (B.right u, t))).symm
  rcases band_cases (show T.X × Band from x) with ⟨⟨i,j⟩,e⟩|⟨⟨i,j⟩,e⟩|e
  · obtain rfl : (show (B.tubePatch L P).domain.X from x) = negativeSide (i, j) := e.symm
    rw [← ((B.innerPatch L P).open_emb.injective ((N i j).symm.trans h))]
    exact Patch.common (P := B.tubePatch L P) (Q := B.innerPatch L P)
      (T.atlas.prod unitIntervalAtlas) (localDiffeo_negativeSide T.atlas (i, j))
      ((SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod B.left_local unitIntervalAtlas.id_local) L.collar_local) (i, j)) (fun x => N x.1 x.2)
  · obtain rfl : (show (B.tubePatch L P).domain.X from x) = positiveSide (i, j) := e.symm
    rw [← ((B.innerPatch L P).open_emb.injective ((S i j).symm.trans h))]
    exact Patch.common (P := B.tubePatch L P) (Q := B.innerPatch L P)
      (T.atlas.prod unitIntervalAtlas) (localDiffeo_positiveSide T.atlas (i, j))
      ((SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod B.right_local unitIntervalAtlas.id_local) L.collar_local) (i, j)) (fun x => S x.1 x.2)
  let t := (show T.X × Band from x).1
  have E : f ((B.collars L).embeddings.p t) = f (L.inner.f y) :=
    ((B.collars L).tube_zero P t).symm.trans ((congrArg ((B.collars L).tube (f := f)) (show (t, (0 : Band)) = x from Prod.ext rfl e.symm)).trans (congrArg Subtype.val h))
  exact (B.inner_not_seams L y (Or.inl ⟨t, (P.injective_off_seam (B.inner_not_seams L y)
          E.symm).symm⟩)).elim

def interiorAtlas : PatchAtlas (B.gluedInterior L P) (n+1) Bool where
  patch x := x.rec (B.innerPatch L P) (B.tubePatch L P)
  onto x := by
    rcases gluing_covers P x.1 (show x.1 ∈ B.gluedInterior L P from x.2) with ⟨w,h⟩|⟨w,h⟩
    · exact ⟨false, w, Subtype.ext h⟩
    · exact ⟨true, w, Subtype.ext h⟩
  agrees := by
    rintro (_|_) (_|_)
    · exact (B.innerPatch L P).compatible_self
    · exact (B.patches_compatible L P).rev
    · exact B.patches_compatible L P
    · exact (B.tubePatch L P).compatible_self

def gluedPatch : Patch X (n+1) :=
  ⟨⟨B.gluedInterior L P, (B.interiorAtlas L P).atlas⟩, Subtype.val,
      (B.gluedInterior L P).2.isOpenEmbedding_subtypeVal⟩

def gluedManifold : CollaredManifold X E := by
  let I := B.gluedPatch L P
  let H := B.gluedCollar L P
  have e : ∀ x, x ∈ range I.f ↔ x ∉ range H.boundary := fun x =>
    ⟨by rintro ⟨w, rfl⟩; exact w.2, fun h => ⟨(show I.domain.X from Subtype.mk x h), rfl⟩⟩
  refine ⟨H, I, e, ?_⟩
  rw [show I.pull H.inside _ = ((B.innerPatch L P).f ∘ L.innerCollar) ∘ Prod.map B.free id by
    funext x; apply I.open_emb.injective; rw [I.map_pull]
    exact (congrArg f (L.map_innerCollar (B.free x.1, x.2)).symm)]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod B.free_local
      unitIntervalAtlas.id_local) (SmoothStructure.LocalDiffeo.comp L.innerCollar_local
      ((B.interiorAtlas L P).localDiffeo false))

def smoothGluing : SmoothGluing L B (B.gluedManifold L P) f where
  model := P
  map_freeCollar _ := rfl
  innerMap := (B.innerPatch L P).f
  tube := (B.tubePatch L P).f
  innerMap_local := (B.interiorAtlas L P).localDiffeo false
  tube_local := (B.interiorAtlas L P).localDiffeo true
  map_innerMap _ := rfl
  map_tube _ := rfl

abbrev quotientManifold : CollaredManifold (B.collars L).embeddings.Glued E :=
  B.gluedManifold L (B.collars L).embeddings.isGluing

def quotientGluing : SmoothGluing L B (B.quotientManifold L) (B.collars L).embeddings.projection :=
  B.smoothGluing L (B.collars L).embeddings.isGluing

end BoundaryPairing
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set Function Metric Filter _root_.Topology TopologicalSpace Gluing
open Sum (inl inr)
noncomputable section
variable {A B C X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X]
variable {s : DisjointEmbeddings A (B ⊕ C)} {f : B ⊕ C→ X} {D : ClosedSpan A B C}
variable (E : s.IsGluing f) (W : ∀ x, (inl (D.a x) = s.p x ∧ inr (D.b x) = s.q x) ∨
        (inl (D.a x) = s.q x ∧ inr (D.b x) = s.p x))
include E W

lemma pushout_of_quotient : D.IsPushout (f ∘ inl) (f ∘ inr) where
  closed_left := IsClosedEmbedding.of_continuous_injective_isClosedMap (E.quotientMap.continuous.comp continuous_inl) (by
    intro u v h; rcases (s.identified_iff ..).1 ((E.eq_iff _ _).1 h) with h|⟨w,k,V⟩|⟨w,k,V⟩
    · exact Sum.inl_injective h
    all_goals rcases W w with ⟨i,j⟩|⟨i,j⟩ <;> first
      | exact (Sum.inl_ne_inr (k.symm.trans j.symm)).elim
      | exact (Sum.inl_ne_inr (V.symm.trans j.symm)).elim)
    (E.closed.comp IsClosedEmbedding.inl.isClosedMap)
  closed_right := IsClosedEmbedding.of_continuous_injective_isClosedMap (E.quotientMap.continuous.comp continuous_inr) (by
    intro u v h; rcases (s.identified_iff ..).1 ((E.eq_iff _ _).1 h) with h|⟨w,k,V⟩|⟨w,k,V⟩
    · exact Sum.inr_injective h
    all_goals rcases W w with ⟨i,j⟩|⟨i,j⟩ <;> first | exact (Sum.inl_ne_inr (i.trans k)).elim | exact (Sum.inl_ne_inr (i.trans V)).elim)
    (E.closed.comp IsClosedEmbedding.inr.isClosedMap)
  eq_iff u v := by
    change f _ = f _ ↔ _; rw [E.eq_iff, s.identified_iff]; constructor
    · rintro (h|⟨w,k,V⟩|⟨w,k,V⟩); cases h
      all_goals rcases W w with ⟨i,j⟩|⟨i,j⟩ <;> first
        | exact ⟨_,Sum.inl_injective (i.trans k),Sum.inr_injective (j.trans V)⟩
        | exact ⟨_,Sum.inl_injective (i.trans V),Sum.inr_injective (j.trans k)⟩
        | exact (Sum.inl_ne_inr (i.trans k)).elim
        | exact (Sum.inl_ne_inr (i.trans V)).elim
    rintro ⟨x,rfl,rfl⟩; rcases W x with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inr (Or.inl ⟨x, h.symm, k.symm⟩)
    exact Or.inr (Or.inr ⟨x, k.symm, h.symm⟩)
  onto x := by
    obtain ⟨x|x,rfl⟩ := E.quotientMap.surjective x
    exact Or.inl ⟨x, rfl⟩; exact Or.inr ⟨x, rfl⟩

end

end OAI.Geometry.Manifold.Gluing
