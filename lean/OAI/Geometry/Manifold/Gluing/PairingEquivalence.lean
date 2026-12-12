import OAI.Geometry.Manifold.Gluing.BoundaryPairing
import OAI.Geometry.Manifold.Gluing.Rounding

/-!
Compatible boundary pairings induce collar-preserving equivalences of the quotients. Successive
pairings compose and factor through the first quotient.
-/

namespace OAI.Geometry.Manifold.Gluing.BoundaryPairing

open Function Filter Set _root_.Topology TopologicalSpace _root_.Manifold Rounding
open scoped ContDiff
noncomputable section
variable {n : ℕ} {B T E B' T' E' : OpenManifold n}

structure Compatible (R : BoundaryPairing B T E) (S : BoundaryPairing B' T' E')
    (e : B.atlas.Diffeo B'.atlas)
    (t : T.atlas.Diffeo T'.atlas) (v : E.atlas.Diffeo E'.atlas) : Prop where
  map_pair : ∀ x, (e (R.left x) = S.left (t x) ∧ e (R.right x) = S.right (t x)) ∨
                (e (R.left x) = S.right (t x) ∧ e (R.right x) = S.left (t x))
  map_free : ∀ x, e (R.free x) = S.free (v x)

namespace Compatible
variable {R : BoundaryPairing B T E} {S : BoundaryPairing B' T' E'} {e : B.atlas.Diffeo B'.atlas}
  {t : T.atlas.Diffeo T'.atlas} {v : E.atlas.Diffeo E'.atlas} (P : R.Compatible S e t v)

variable {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] {L : CollaredManifold X B}
    {L' : CollaredManifold X' B'}
  {g : X ≃ₜ X'} (I : L.PreservesCollar L' e g)
include P
lemma flip : S.Compatible R e.symm t.symm v.symm := by
  constructor
  · intro x
    rcases P.map_pair (t.symm x) with ⟨h,k⟩|⟨h,k⟩ <;> rw [Diffeomorph.apply_symm_apply] at h k
    all_goals first
      | exact Or.inl ⟨(Equiv.symm_apply_eq (e := e.toEquiv)).2 h.symm, (Equiv.symm_apply_eq (e := e.toEquiv)).2 k.symm⟩
      | exact Or.inr ⟨(Equiv.symm_apply_eq (e := e.toEquiv)).2 k.symm, (Equiv.symm_apply_eq (e := e.toEquiv)).2 h.symm⟩
  intro x; apply (show Injective e from e.injective); rw [Diffeomorph.apply_symm_apply, P.map_free, Diffeomorph.apply_symm_apply]

variable (e R S) in
def unswapped : Set T.X := (e ∘ R.left) ⁻¹' range S.left

lemma mem_unswapped (x) :
    x ∈ unswapped R S e ↔ e (R.left x) = S.left (t x) ∧ e (R.right x) = S.right (t x) := by
  constructor
  · intro h; rcases P.map_pair x with E|⟨k,-⟩; exact E
    rcases h with ⟨w, h⟩
    exact (S.left_ne_right w _ (h.trans k)).elim
  exact fun ⟨E, _⟩ => ⟨_, E.symm⟩

lemma map_swapped (x) (H : x ∉ unswapped R S e) :
    e (R.left x) = S.right (t x) ∧ e (R.right x) = S.left (t x) :=
  (P.map_pair x).resolve_left fun h => H ((P.mem_unswapped x).2 h)

omit P in
lemma isClopen_unswapped : IsClopen (unswapped R S e) := ((show IsClopen (range S.left) from
  ⟨S.closed_left.isClosed_range, IsLocalDiffeomorph.isOpen_range S.left_local⟩).preimage (e.continuous.comp R.closed_left.continuous))

def tubeMap (_ : R.Compatible S e t v) (x : T.X × Gluing.Band) : T'.X × Band := by
  classical
  exact (t x.1, if x.1 ∈ unswapped R S e then x.2 else Band.reflect x.2)

lemma tubeMap_unswapped (x) (h : x.1 ∈ unswapped R S e) : P.tubeMap x = (t x.1, x.2) := by
  simp [tubeMap, h]

lemma tubeMap_swapped (x) (h : x.1 ∉ unswapped R S e) :
    P.tubeMap x = (t x.1, Band.reflect x.2) := by
  simp [tubeMap, h]

lemma tubeMap_local :
    (T.atlas.prod bandAtlas).LocalDiffeo (T'.atlas.prod bandAtlas) P.tubeMap := fun x => by
  by_cases h : x.1 ∈ unswapped R S e
  · refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq
      ((SmoothStructure.LocalDiffeo.prod t.isLocalDiffeomorph bandAtlas.id_local) x) ?_
    filter_upwards [continuousAt_fst (p := x) (isClopen_unswapped.2.mem_nhds h)] with y hy
    exact (P.tubeMap_unswapped y hy).symm
  refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq
    ((SmoothStructure.LocalDiffeo.prod t.isLocalDiffeomorph reflection.isLocalDiffeomorph) x) ?_
  filter_upwards [continuousAt_fst (p := x) (isClopen_unswapped.1.isOpen_compl.mem_nhds h)] with y
    hy
  exact (P.tubeMap_swapped y hy).symm

include I
lemma map_identified (x y : X) (h : (R.collars L).embeddings.Identified x y) :
    (S.collars L').embeddings.Identified (g x) (g y) := by
  rcases h with x|x|x
  · exact .refl _
  · change (S.collars L').embeddings.Identified (g (L.collar.boundary (R.left x)))
      (g (L.collar.boundary (R.right x)))
    rw [I.map_boundary,I.map_boundary]; rcases P.map_pair x with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    exact .forward _; exact .backward _
  · change (S.collars L').embeddings.Identified (g (L.collar.boundary (R.right x)))
      (g (L.collar.boundary (R.left x)))
    rw [I.map_boundary,I.map_boundary]; rcases P.map_pair x with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    exact .backward _; exact .forward _

variable {N : CollaredManifold Y E} {N' : CollaredManifold Y' E'} {f : X' → Y'}
  (C : S.SmoothGluing L' N' f)
    {k : Y' ≃ₜ Y} (J : N'.PreservesCollar N v.symm k)

lemma isGluing_transfer (D : (S.collars L').embeddings.IsGluing f) (k : Y' ≃ₜ Y) :
    (R.collars L).embeddings.IsGluing ((k ∘ f) ∘ g) := by
  refine ⟨(k.isQuotientMap.comp D.quotientMap).comp g.isQuotientMap, fun x y => ?_⟩
  simp only [comp_apply, k.injective.eq_iff, D.eq_iff]; constructor
  · intro h; simpa only [Homeomorph.symm_apply_apply] using P.flip.map_identified I.symm _ _ h
  exact P.map_identified I _ _

lemma transfer_tube (D : (S.collars L').embeddings.IsGluing f) (k : Y' ≃ₜ Y)
    (x : T.X × Gluing.Band) :
    (((R.collars L).tube (f := (k ∘ f) ∘ g)) x) = k ((S.collars L').tube (f := f)
        (P.tubeMap x)) := by
  -- On full collar, not just ends.
  rcases x with ⟨x,u⟩; rcases Band.pos_or_neg u with ⟨u,rfl⟩|⟨u,rfl⟩ <;> by_cases h : x ∈ unswapped R S e
  · rw [P.tubeMap_unswapped _ h]
    refine ((R.collars L).pos (P.isGluing_transfer I D k) (x, u)).trans ?_
    have H := congrArg (fun t => L'.collar.map (t, u)) ((P.mem_unswapped x).1 h).2
    exact (congrArg (k ∘ f) ((I.map_collar ..).trans H)).trans
      (congrArg k ((S.collars L').pos D (t x, u)).symm)
  · rw [P.tubeMap_swapped _ h]
    refine ((R.collars L).pos (P.isGluing_transfer I D k) (x, u)).trans ?_
    have H := congrArg (fun t => L'.collar.map (t, u)) (P.map_swapped x h).2
    exact (congrArg (k ∘ f) ((I.map_collar ..).trans H)).trans
      (congrArg k ((S.collars L').neg (f := f) (t x, u)).symm)
  · rw [P.tubeMap_unswapped _ h]
    refine ((R.collars L).neg (f := (k ∘ f) ∘ g) (x, u)).trans ?_
    have H := congrArg (fun t => L'.collar.map (t, u)) ((P.mem_unswapped x).1 h).1
    exact (congrArg (k ∘ f) ((I.map_collar ..).trans H)).trans
      (congrArg k ((S.collars L').neg (f := f) (t x, u)).symm)
  · rw [P.tubeMap_swapped _ h]; dsimp only [Prod.fst, Prod.snd]; rw [Band.flip_neg]
    refine ((R.collars L).neg (f := (k ∘ f) ∘ g) (x, u)).trans ?_
    have H := congrArg (fun t => L'.collar.map (t, u)) (P.map_swapped x h).1
    exact (congrArg (k ∘ f) ((I.map_collar ..).trans H)).trans
      (congrArg k ((S.collars L').pos D (t x, u)).symm)

def transfer : R.SmoothGluing L N ((k ∘ f) ∘ g) := by
  refine ⟨P.isGluing_transfer I C.model k, fun ⟨x, u⟩ => ?_, (J.innerDiffeo ∘ C.innerMap) ∘
      I.innerDiffeo, J.innerDiffeo ∘ C.tube ∘ P.tubeMap,
    fun x => ?_, fun x => ?_, SmoothStructure.LocalDiffeo.comp I.innerDiffeo.isLocalDiffeomorph (SmoothStructure.LocalDiffeo.comp C.innerMap_local J.innerDiffeo.isLocalDiffeomorph),
    SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp P.tubeMap_local C.tube_local) J.innerDiffeo.isLocalDiffeomorph⟩
  · rw [comp_apply, comp_apply]; change N.collar.map (x, u) = k (f (g (L.collar.map (R.free x, u))))
    rw [I.map_collar, P.map_free, ← (show N'.collar.map (v x, u) = _ from
      (show N'.collar.map (v x, u) = f (L'.collar.map (S.free (v x), u)) from C.map_freeCollar _)), J.map_collar,
      Diffeomorph.symm_apply_apply]
  · simp only [comp_apply, J.map_innerDiffeo, C.map_innerMap, I.map_innerDiffeo]
  · simp only [comp_apply, J.map_innerDiffeo, C.map_tube, P.transfer_tube I C.model k]

end Compatible
end

end OAI.Geometry.Manifold.Gluing.BoundaryPairing

namespace OAI.Geometry.Manifold.Gluing.BoundaryPairing

open Set TopologicalSpace _root_.Topology Filter Function _root_.Manifold
open scoped ContDiff
open Sum (inl inr)
noncomputable section
variable {n : ℕ} {R T E T' E' : OpenManifold n} (B : BoundaryPairing R T E)
  (B' : BoundaryPairing E T' E')

-- Pair composition by listing legs.
def thenPair : BoundaryPairing R (T.sum T') E' := by
  refine ofEmbeddings (R := R) (T := T.sum T') (Sum.elim B.left (B.free ∘ B'.left))
    (Sum.elim B.right (B.free ∘ B'.right))
    (B.free ∘ B'.free)
    (SmoothStructure.localDiffeo_of_sum T.atlas T'.atlas R.atlas B.left_local (SmoothStructure.LocalDiffeo.comp B'.left_local B.free_local))
    (SmoothStructure.localDiffeo_of_sum T.atlas T'.atlas R.atlas B.right_local (SmoothStructure.LocalDiffeo.comp B'.right_local B.free_local))
    (SmoothStructure.LocalDiffeo.comp B'.free_local B.free_local) ?_ ?_ (B.closed_free.injective.comp B'.closed_free.injective) ?_ ?_ ?_ ?_
  · rintro (x|x) (y|y) e
    exact congrArg inl (B.closed_left.injective e); exact (B.left_ne_free x (B'.left y) e).elim
    exact (B.left_ne_free y (B'.left x) e.symm).elim; exact congrArg inr (B'.closed_left.injective (B.closed_free.injective e))
  · rintro (x|x) (y|y) e
    exact congrArg inl (B.closed_right.injective e); exact (B.right_ne_free x (B'.right y) e).elim
    exact (B.right_ne_free y (B'.right x) e.symm).elim; exact congrArg inr (B'.closed_right.injective (B.closed_free.injective e))
  · rintro (x|x) (y|y)
    exact B.left_ne_right _ _; exact B.left_ne_free _ _; exact (B.right_ne_free _ _).symm
    exact fun e => B'.left_ne_right x y (B.closed_free.injective e)
  · rintro (x|x) y; exact B.left_ne_free _ _; exact fun e => B'.left_ne_free x y (B.closed_free.injective e)
  · rintro (x|x) y; exact B.right_ne_free _ _; exact fun e => B'.right_ne_free x y (B.closed_free.injective e)
  · intro z; rcases B.covers z with ⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
    · exact Or.inl ⟨inl z, rfl⟩
    · exact Or.inr <| Or.inl ⟨inl z,rfl⟩
    rcases B'.covers z with ⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
    · exact Or.inl ⟨inr z, rfl⟩
    · exact Or.inr <| Or.inl ⟨inr z,rfl⟩
    · exact Or.inr <| Or.inr ⟨z,rfl⟩

variable {M X Y : Type} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
  {L : CollaredManifold M R} {N : CollaredManifold X E} {N' : CollaredManifold Y E'} {f : M → X}
    {g : X → Y}
namespace SmoothGluing
variable {B B'} (C : B.SmoothGluing L N f) (D : B'.SmoothGluing N N' g)

include C
private lemma paired_thenPair (x y) : ((B.thenPair B').collars L).embeddings.Paired x y ↔
    (B.collars L).embeddings.Paired x y ∨ (B'.collars N).embeddings.Paired (f x) (f y) := by
  constructor
  · rintro ⟨a|a,h,k⟩
    · exact Or.inl ⟨a, h, k⟩
    exact Or.inr ⟨a, (C.map_free_boundary _).trans (congrArg f h), (C.map_free_boundary _).trans
        (congrArg f k)⟩
  rintro (⟨a,h,k⟩|⟨a,h,k⟩)
  · exact ⟨inl a, h, k⟩
  exact ⟨inr a, C.model.injective_off_seam (B.freeCollar_not_seams L (B'.left a, 0))
      ((C.map_free_boundary (B'.left a)).symm.trans h),
                 C.model.injective_off_seam (B.freeCollar_not_seams L (B'.right a, 0)) ((C.map_free_boundary (B'.right a)).symm.trans k)⟩

include D
lemma isGluing_comp : ((B.thenPair B').collars L).embeddings.IsGluing (g ∘ f) := by
  refine ⟨D.model.quotientMap.comp C.model.quotientMap, fun x y => ?_⟩
  change g (f x) = g (f y) ↔ _
  rw [D.model.eq_iff, DisjointEmbeddings.identified_iff, DisjointEmbeddings.identified_iff, C.paired_thenPair, C.paired_thenPair, C.model.eq_iff, DisjointEmbeddings.identified_iff]; grind

def comp : SmoothGluing L (B.thenPair B') N' (g ∘ f) := by
  let S := B.thenPair B'
  let W := (S.collars L).tube (f := g ∘ f)
  let link : (T.sum T').X × Band → _ :=
    Sum.elim (D.innerMap ∘ C.tube) D.tube ∘ (Homeomorph.sumProdDistrib : (T.X ⊕ T'.X) × Band ≃ₜ _)
  have F : (S.collars L).embeddings.IsGluing (g ∘ f) := C.isGluing_comp D
  refine ⟨F, fun x => (D.map_freeCollar x).trans (congrArg g (C.map_freeCollar (B'.free x.1, x.2))),
    D.innerMap ∘ C.innerMap, link, fun x => (D.map_innerMap _).trans (congrArg g (C.map_innerMap _)), ?_, SmoothStructure.LocalDiffeo.comp C.innerMap_local D.innerMap_local,
    SmoothStructure.localDiffeo_of_sum_prod T.atlas T'.atlas bandAtlas link (SmoothStructure.LocalDiffeo.comp C.tube_local D.innerMap_local) D.tube_local⟩
  rintro ⟨u, t⟩; change N'.inner.f _ = W _

  rcases u with u | u
  · change N'.inner.f (D.innerMap (C.tube (u, t))) = _
    rw [D.map_innerMap,C.map_tube]; rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact (congrArg g ((B.collars L).pos C.model (u, t))).trans
        ((S.collars L).pos F (inl u, t)).symm
    exact (congrArg g ((B.collars L).neg (u, t))).trans ((S.collars L).neg (f := g ∘ f)
        (inl u, t)).symm
  · change N'.inner.f (D.tube (u, t)) = _
    rw [D.map_tube]; rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact ((B'.collars N).pos D.model (u, t)).trans
        ((congrArg g (C.map_freeCollar (B'.right u, t))).trans
        ((S.collars L).pos F (inr u, t)).symm)
    exact ((B'.collars N).neg (u, t)).trans ((congrArg g (C.map_freeCollar (B'.left u, t))).trans
      ((S.collars L).neg (f := g ∘ f) (inr u, t)).symm)

end SmoothGluing
end

end OAI.Geometry.Manifold.Gluing.BoundaryPairing

namespace OAI.Geometry.Manifold.Gluing

open Set Function _root_.Topology TopologicalSpace Filter _root_.Manifold
open scoped ContDiff
noncomputable section
variable {M X Y Z : Type} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {n : ℕ} {R T E T' E' : OpenManifold n}
namespace DisjointEmbeddings.IsGluing
variable {K : DisjointEmbeddings X M} {f : M → Y} {g : M → Z}
variable (P : K.IsGluing f) (Q : K.IsGluing g)

def desc (y : Y) : Z := g (P.quotientMap.surjective.hasRightInverse.choose y)

include Q
lemma desc_apply (x : M) : P.desc (g := g) (f x) = g x :=
  (Q.eq_iff ..).2 ((P.eq_iff ..).1 (P.quotientMap.surjective.hasRightInverse.choose_spec _))

def homeomorph : Y ≃ₜ Z where
  toFun := P.desc
  continuous_toFun := P.quotientMap.continuous_iff.mpr (by rw [show P.desc ∘ f = g from funext (P.desc_apply Q)]; exact Q.quotientMap.continuous)
  invFun := Q.desc
  continuous_invFun := Q.quotientMap.continuous_iff.mpr (by rw [show Q.desc ∘ g = f from funext (Q.desc_apply P)]; exact P.quotientMap.continuous)
  left_inv x := by obtain ⟨x,rfl⟩ := P.quotientMap.surjective x; rw [P.desc_apply Q,Q.desc_apply P]
  right_inv x := by obtain ⟨x,rfl⟩ := Q.quotientMap.surjective x; rw [Q.desc_apply P,P.desc_apply Q]

end DisjointEmbeddings.IsGluing

namespace BoundaryPairing

abbrev reflDiffeo (S : OpenManifold n) : S.atlas.Diffeo S.atlas := Diffeomorph.refl ..

lemma compatible_refl (C : BoundaryPairing R T E) :
    C.Compatible C (reflDiffeo R) (reflDiffeo T) (reflDiffeo E) :=
  ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => rfl⟩

namespace SmoothGluing
variable {C : BoundaryPairing R T E} {L : CollaredManifold M R} {N : CollaredManifold X E}
  {N' : CollaredManifold Y E} {f : M → X} {g : M → Y}
variable (P : C.SmoothGluing L N f) (Q : C.SmoothGluing L N' g)

def homeomorph : X ≃ₜ Y := P.model.homeomorph Q.model

lemma homeomorph_apply (x : M) : P.homeomorph Q (f x) = g x := P.model.desc_apply Q.model x

lemma homeomorph_tube (x) : P.homeomorph Q (N.inner.f (P.tube x)) = N'.inner.f (Q.tube x) := by
  rw [P.map_tube,Q.map_tube]; rcases bandPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [DisjointCollars.neg, DisjointCollars.neg, P.homeomorph_apply Q]
  · rw [DisjointCollars.pos _ P.model, DisjointCollars.pos _ Q.model, P.homeomorph_apply Q]

lemma inner (x : N.inner.domain.X) : (P.homeomorph Q) (N.inner.f x) ∈ range N'.inner.f := by
  rcases P.covered x with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact ⟨Q.innerMap y, by rw [Q.map_innerMap, P.map_innerMap, P.homeomorph_apply Q]⟩
  · exact ⟨Q.tube y, (P.homeomorph_tube Q y).symm⟩

theorem preservesCollar : N.PreservesCollar N' (reflDiffeo E) (P.homeomorph Q) := by
  let K : N.inner.domain.X → N'.inner.domain.X :=
    N'.inner.pull ((P.homeomorph Q) ∘ N.inner.f) (P.inner Q)
  have h (x) : N'.inner.f (K x) = (P.homeomorph Q) (N.inner.f x) := N'.inner.map_pull ..
  refine CollaredManifold.PreservesCollar.certify ?_ h ?_
  · intro x t; rw [P.map_freeCollar, Q.map_freeCollar, P.homeomorph_apply]; rfl
  intro x; rcases P.covered x with ⟨y,rfl⟩|⟨y,rfl⟩
  · apply SmoothStructure.LocalDiffeoAt.cancel_right (P.innerMap_local y)
    rw [show K ∘ P.innerMap = Q.innerMap from funext (fun x => N'.inner.open_emb.injective
      ((h _).trans ((congrArg (P.homeomorph Q) (P.map_innerMap x)).trans ((P.homeomorph_apply Q _).trans (Q.map_innerMap x).symm))))]
    exact Q.innerMap_local _
  · apply SmoothStructure.LocalDiffeoAt.cancel_right (P.tube_local y)
    rw [show K ∘ P.tube = Q.tube from funext (fun x => N'.inner.open_emb.injective
      ((h _).trans (P.homeomorph_tube Q x)))]
    exact Q.tube_local _

variable {C' : BoundaryPairing E T' E'} {N'' : CollaredManifold Z E'} {p : M → Z}
variable (A : (C.thenPair C').SmoothGluing L N'' p)

def factorMap : X → Z :=
  ((P.comp (C'.quotientGluing N)).homeomorph A) ∘ (C'.collars N).embeddings.projection

def factorGluing : C'.SmoothGluing N N'' (P.factorMap A) :=
  (compatible_refl C').transfer (CollaredManifold.PreservesCollar.refl _) (C'.quotientGluing N)
    ((P.comp (C'.quotientGluing N)).preservesCollar A)

lemma factorMap_apply (x : M) : P.factorMap A (f x) = p x :=
  (P.comp (C'.quotientGluing N)).homeomorph_apply A x

end SmoothGluing
end BoundaryPairing
end

end OAI.Geometry.Manifold.Gluing

/-! ## Transport itself by an order comparison, lifting the source map -/

namespace OAI.Geometry.Manifold.Gluing.BoundaryPairing

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable {n : ℕ} {R T E R' T' E' : OpenManifold n} {A B X Y : Type} [TopologicalSpace A]
  [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
variable {P : CollaredManifold A R} {Q : CollaredManifold B R'} {W : CollaredManifold X E}
  {V : CollaredManifold Y E'} {f : A → X} {g : B → Y}
  {C : BoundaryPairing R T E} {D : BoundaryPairing R' T' E'} {e : R.atlas.Diffeo R'.atlas}
  {t : T.atlas.Diffeo T'.atlas} {v : E.atlas.Diffeo E'.atlas} {s : A ≃ₜ B}
namespace Compatible
variable (K : C.Compatible D e t v) (L : P.PreservesCollar Q e s) (F : C.SmoothGluing P W f)
  (G : D.SmoothGluing Q V g)

def transferTarget : D.SmoothGluing Q (W.transfer v (Homeomorph.refl X)) (f ∘ s.symm) :=
  K.flip.transfer L.symm F (CollaredManifold.transfer_preservesCollar ..)

def lift : X ≃ₜ Y := (K.transferTarget L F).homeomorph G

lemma lift_preservesCollar : W.PreservesCollar V v (K.lift L F G) :=
  (CollaredManifold.transfer_preservesCollar W v (Homeomorph.refl X)).trans
    ((K.transferTarget L F).preservesCollar G)

lemma commutes (x : A) : K.lift L F G (f x) = g (s x) := (congrArg (K.lift L F G)
    (congrArg f (s.left_inv x).symm)).trans ((K.transferTarget L F).homeomorph_apply G (s x))

end Compatible
end

end OAI.Geometry.Manifold.Gluing.BoundaryPairing

namespace OAI.Geometry.Manifold.Gluing.BoundaryPairing

open Set Function _root_.Topology TopologicalSpace Filter _root_.Manifold
open scoped ContDiff
noncomputable section
variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
 {n : ℕ} {R T E : OpenManifold n}

structure AmbientGluing (C : BoundaryPairing R T E) (L : CollaredManifold X R)
    (N : CollaredManifold Y E) (f : X → Y)
    (K : SmoothStructure A (n+1)) (p : Y → A) (j : T.X × Band → A) : Prop where
  inj : Injective p
  target_local : N.inner.domain.atlas.LocalDiffeo K (p ∘ N.inner.f)
  source_local : L.inner.domain.atlas.LocalDiffeo K (p ∘ (f ∘ L.inner.f))
  tube_local : (T.atlas.prod bandAtlas).LocalDiffeo K j
  tube_left x t : j (x, Band.neg t) = p (f (L.collar.map (C.left x, t)))
  tube_right x t : j (x, Band.pos t) = p (f (L.collar.map (C.right x, t)))
  map_free x t : N.collar.map (x, t) = f (L.collar.map (C.free x, t))
  quotientMap : IsQuotientMap f
  identified_of_eq : ∀ x y, f x = f y → ((C.collars L).embeddings).Identified x y

namespace AmbientGluing
variable {C : BoundaryPairing R T E} {L : CollaredManifold X R} {N : CollaredManifold Y E}
  {f : X → Y}
 {K : SmoothStructure A (n+1)} {p : Y → A} {j : T.X × Band → A} (W : AmbientGluing C L N f K p j)
include W
lemma identifies (x) : f (L.collar.boundary (C.left x)) = f (L.collar.boundary (C.right x)) := W.inj
  ((W.tube_left x 0).symm.trans (by rw [Band.neg_zero]; exact W.tube_right x 0))

theorem model : (C.collars L).embeddings.IsGluing f := by
  refine ⟨W.quotientMap,fun x y => ⟨W.identified_of_eq x y, fun h => ?_⟩⟩; rcases h with _|x|x
  · rfl
  · exact W.identifies x
  exact (W.identifies x).symm

lemma inner_mem_interior (x : L.inner.domain.X) : f (L.inner.f x) ∈ range N.inner.f := by
  apply (N.mem_inner_iff _).2; rintro ⟨z, H⟩
  exact L.inner_not_boundary x ⟨_, W.model.injective_off_seam (C.freeCollar_not_seams L (z, 0))
      ((W.map_free z 0).symm.trans H)⟩

lemma tube_mem_interior (x : T.X × Band) : ((C.collars L).tube (f := f)) x ∈ range N.inner.f := by
  apply (N.mem_inner_iff _).2; rintro ⟨z, h⟩
  have k := C.tube_mem_gluedInterior L W.model x
  exact k ⟨_, (W.map_free z 0).symm.trans h⟩

lemma map_tube : p ∘ ((C.collars L).tube (f := f)) = j := by
  funext x; rcases bandPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [comp_apply, DisjointCollars.neg]; exact (W.tube_left ..).symm
  rw [comp_apply, DisjointCollars.pos _ W.model]; exact (W.tube_right ..).symm

def smoothGluing : C.SmoothGluing L N f := by
  let i := N.inner.pull (f ∘ L.inner.f) W.inner_mem_interior; let g := N.inner.pull ((C.collars L).tube (f := f)) W.tube_mem_interior
  have I := W.inj.comp N.inner.open_emb.injective
  refine ⟨W.model, fun x => W.map_free .., i, g, fun x => N.inner.map_pull W.inner_mem_interior x,
      fun x => N.inner.map_pull W.tube_mem_interior x,
    fun x => ?_, fun x => ?_⟩
  · apply SmoothStructure.cancel_left (W.target_local (i x)) I
    rw [show (p ∘ N.inner.f) ∘ i = p ∘ (f ∘ L.inner.f) from funext
        (fun v => congrArg p (N.inner.map_pull W.inner_mem_interior v))]
    exact W.source_local x
  apply SmoothStructure.cancel_left (W.target_local (g x)) I
  rw [show (p ∘ N.inner.f) ∘ g = p ∘ ((C.collars L).tube (f := f)) from funext (fun v => congrArg p (N.inner.map_pull W.tube_mem_interior v)), W.map_tube]; exact W.tube_local x

end AmbientGluing
end

end OAI.Geometry.Manifold.Gluing.BoundaryPairing
