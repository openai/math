import OAI.Geometry.Manifold.Gluing.CollarShift
import OAI.Geometry.Manifold.Gluing.PairingEquivalence

/-!
Inserting a cylinder along a paired boundary realizes the original identification by gluing its two
ends to the paired faces.
-/

namespace OAI.Geometry.Manifold.Gluing.BoundaryPairing

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold
open Sum (inl inr)
open scoped ContDiff
noncomputable section
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace M]
variable {n : ℕ} {R : OpenManifold n}

def double (R : OpenManifold n) : BoundaryPairing (R.sum R) R (OpenManifold.empty n) := by
  refine ofEmbeddings inl inr Empty.elim (SmoothStructure.localDiffeo_inl R.atlas R.atlas)
    (SmoothStructure.localDiffeo_inr R.atlas R.atlas)
    (fun x : Empty => x.elim) Sum.inl_injective Sum.inr_injective (fun {x y} => x.elim)
    (fun _ _ h => Sum.inl_ne_inr h) (fun _ e => e.elim) (fun _ e => e.elim) ?_
  rintro (x|x)
  · exact Or.inl (mem_range_self x)
  exact Or.inr <| Or.inl (mem_range_self x)

variable (L : CollaredManifold X R) (B : CollaredManifold Y R)

lemma identified_inl (x u : X) :
    ((double R).collars (L.sum B)).embeddings.Identified (inl x) (inl u) ↔ x = u := by
  rw [DisjointEmbeddings.identified_iff]; constructor
  · rintro (h|⟨a,-,h⟩|⟨a,-,h⟩)
    exact Sum.inl_injective h; cases h; cases h
  rintro rfl; exact Or.inl rfl

lemma identified_inr (x u : Y) :
    ((double R).collars (L.sum B)).embeddings.Identified (inr x) (inr u) ↔ x = u := by
  rw [DisjointEmbeddings.identified_iff]; constructor
  · rintro (h|⟨a,h,-⟩|⟨a,h,-⟩); exact Sum.inr_injective h; cases h; cases h
  rintro rfl; exact Or.inl rfl

lemma identified_inl_inr (x : X) (y : Y) :
    ((double R).collars (L.sum B)).embeddings.Identified (inl x) (inr y) ↔
    ∃ z, L.collar.boundary z = x ∧ B.collar.boundary z = y := by
  rw [DisjointEmbeddings.identified_iff]; constructor
  · rintro (h|⟨a,h,k⟩|⟨a,h,-⟩); cases h
    exact ⟨a, Sum.inl_injective h, Sum.inr_injective k⟩; cases h
  rintro ⟨z,rfl,rfl⟩; exact Or.inr <| Or.inl ⟨z,rfl,rfl⟩

variable (A : SmoothStructure Z (n+1)) {f : X ⊕ Y → Z}
variable {i : CollarGluing L.collar B.collar Z}

lemma isGluing_double (i : CollarGluing L.collar B.collar Z) :
    ((double R).collars (L.sum B)).embeddings.IsGluing (Sum.elim i.i i.j) := by
  constructor
  · apply (isClosedMap_sum.mpr ⟨i.pushout.closed_left.isClosedMap,
          i.pushout.closed_right.isClosedMap⟩).isQuotientMap
      (i.pushout.closed_left.continuous.sumElim i.pushout.closed_right.continuous)
    intro x; rcases i.pushout.onto x with ⟨w,rfl⟩|⟨w,rfl⟩
    exact ⟨inl w, rfl⟩; exact ⟨inr w, rfl⟩
  rintro (x|x) (y|y)
  · exact i.pushout.closed_left.injective.eq_iff.trans (identified_inl ..).symm
  · exact (i.pushout.eq_iff ..).trans (identified_inl_inr ..).symm
  · rw [show (((double R).collars (L.sum B)).embeddings.Identified (inr x) (inl y)) ↔ (((double R).collars (L.sum B)).embeddings.Identified (inl y) (inr x)) from by rw [DisjointEmbeddings.identified_iff, DisjointEmbeddings.identified_iff]; grind, eq_comm]
    exact (i.pushout.eq_iff ..).trans (identified_inl_inr ..).symm
  exact i.pushout.closed_right.injective.eq_iff.trans (identified_inr ..).symm

def doubleGluing (D : i.Smooth A) :
    (double R).SmoothGluing (L.sum B) (CollaredManifold.ofBoundaryless A) (Sum.elim i.i i.j) := by
  refine ⟨isGluing_double .., fun x => x.1.elim, Sum.elim (i.i ∘ L.inner.f) (i.j ∘ B.inner.f),
      i.tube, ?_, ?_, ?_, D.tube_local⟩
  · rintro (x|x) <;> rfl
  · intro x; rcases bandPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact (i.tube_neg x.1 x.2).trans (DisjointCollars.neg ((double R).collars (L.sum B))
          (f := Sum.elim i.i i.j) x).symm
    · exact (i.tube_pos x.1 x.2).trans (DisjointCollars.pos ((double R).collars (L.sum B))
          (isGluing_double ..) x).symm
  exact SmoothStructure.localDiffeo_of_sum L.inner.domain.atlas B.inner.domain.atlas A D.red D.blue

variable {L B A}
variable (V : (double R).SmoothGluing (L.sum B) (CollaredManifold.ofBoundaryless A) f)

def collarGluing : CollarGluing L.collar B.collar Z where
  i := f ∘ inl
  j := f ∘ inr
  pushout := by
    constructor
    · refine IsClosedEmbedding.of_continuous_injective_isClosedMap
        (V.model.quotientMap.continuous.comp continuous_inl) (fun {x y} h => ?_)
        (V.model.closed.comp IsClosedEmbedding.inl.isClosedMap)
      exact (identified_inl ..).1 ((V.model.eq_iff (inl x) (inl y)).1 h)
    · refine IsClosedEmbedding.of_continuous_injective_isClosedMap
        (V.model.quotientMap.continuous.comp continuous_inr) (fun {x y} h => ?_)
        (V.model.closed.comp IsClosedEmbedding.inr.isClosedMap)
      exact (identified_inr ..).1 ((V.model.eq_iff (inr x) (inr y)).1 h)
    · intro u v; exact (V.model.eq_iff ..).trans (identified_inl_inr ..)
    · intro x; obtain ⟨u|u,rfl⟩ := V.model.quotientMap.surjective x
      exact Or.inl ⟨u, rfl⟩; exact Or.inr ⟨u, rfl⟩

lemma collarGluing_smooth : (collarGluing V).Smooth A := by
  let E : CollarGluing L.collar B.collar Z := collarGluing V
  constructor
  · have h :
        (collarGluing V).i ∘ L.inner.f = V.innerMap ∘ (show L.inner.domain.X →
            (L.sum B).inner.domain.X from inl) :=
      funext fun x => (V.map_innerMap (inl x)).symm
    rw [h]; exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl L.inner.domain.atlas B.inner.domain.atlas) V.innerMap_local
  · have h :
        (collarGluing V).j ∘ B.inner.f = V.innerMap ∘ (show B.inner.domain.X →
            (L.sum B).inner.domain.X from inr) :=
      funext fun x => (V.map_innerMap (inr x)).symm
    rw [h]; exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr L.inner.domain.atlas B.inner.domain.atlas) V.innerMap_local
  · rw [show (collarGluing V).tube = V.tube by
      funext x; rcases bandPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact (E.tube_neg x.1 x.2).trans (((DisjointCollars.neg _ x).symm).trans
            (V.map_tube _).symm)
      · exact (E.tube_pos x.1 x.2).trans (((DisjointCollars.pos _ V.model x).symm).trans (V.map_tube _).symm)]
    exact V.tube_local

end

end OAI.Geometry.Manifold.Gluing.BoundaryPairing

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology Function _root_.Manifold
open Sum (inl inr)
open scoped ContDiff
noncomputable section
variable {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y'] {n : ℕ}
variable {R R' T T' E E' : OpenManifold n}
namespace BoundaryPairing

def none (R : OpenManifold n) : BoundaryPairing R (OpenManifold.empty n) R :=
  ofEmbeddings Empty.elim Empty.elim id (fun (x : Empty) => x.elim) (fun (x : Empty) => x.elim)
    R.atlas.id_local
    (fun {x _} => x.elim) (fun {x _} => x.elim) injective_id (fun x => x.elim) (fun x => x.elim)
    (fun x => x.elim) (fun z => Or.inr (Or.inr (mem_range_self z)))

def identityGluing (L : CollaredManifold X R) : (none R).SmoothGluing L L id where
  model := by
    refine ⟨IsQuotientMap.id, fun x y => ?_⟩; rw [DisjointEmbeddings.identified_iff]; constructor
    · intro h; exact Or.inl h
    rintro (h|⟨w,h⟩|⟨w,h⟩); exact h; exact w.elim; exact w.elim
  map_freeCollar x := rfl
  innerMap := id
  map_innerMap x := rfl
  tube x := x.1.elim
  map_tube x := x.1.elim
  innerMap_local := L.inner.domain.atlas.id_local
  tube_local x := x.1.elim

private lemma sumMap_ne {X Y Z W X' Y' : Type*} {f : X → Y} {g : W → Y}
    {F : X' → Y'} {G : Z → Y'} (h : ∀ x y, f x ≠ g y) (k : ∀ x y, F x ≠ G y) :
    ∀ x y, Sum.map f F x ≠ Sum.map g G y := by
  rintro (x|x) (y|y) e
  exact h _ _ (Sum.inl_injective e); cases e; cases e; exact k _ _ (Sum.inr_injective e)

variable (C : BoundaryPairing R T E) (D : BoundaryPairing R' T' E')

def sum : BoundaryPairing (R.sum R') (T.sum T') (E.sum E') := by
  refine ofEmbeddings (T := T.sum T') (Sum.map C.left D.left) (Sum.map C.right D.right)
    (Sum.map C.free D.free)
    (SmoothStructure.LocalDiffeo.sum _ _ C.left_local D.left_local) (SmoothStructure.LocalDiffeo.sum _ _ C.right_local D.right_local) (SmoothStructure.LocalDiffeo.sum _ _ C.free_local D.free_local)
    ((Collar.isOpenEmbedding_sumMap (SmoothStructure.LocalDiffeo.isOpenEmbedding C.left_local C.closed_left.injective) (SmoothStructure.LocalDiffeo.isOpenEmbedding D.left_local D.closed_left.injective)).injective)
    ((Collar.isOpenEmbedding_sumMap (SmoothStructure.LocalDiffeo.isOpenEmbedding C.right_local C.closed_right.injective) (SmoothStructure.LocalDiffeo.isOpenEmbedding D.right_local D.closed_right.injective)).injective)
    ((Collar.isOpenEmbedding_sumMap (SmoothStructure.LocalDiffeo.isOpenEmbedding C.free_local C.closed_free.injective) (SmoothStructure.LocalDiffeo.isOpenEmbedding D.free_local D.closed_free.injective)).injective)
    (sumMap_ne C.left_ne_right D.left_ne_right) (sumMap_ne C.left_ne_free D.left_ne_free) (sumMap_ne C.right_ne_free D.right_ne_free) ?_
  rintro (x|x)
  · exact ((or_congr Collar.inl_mem_range (or_congr Collar.inl_mem_range Collar.inl_mem_range))).2
      (C.covers x)
  exact ((or_congr Collar.inr_mem_range (or_congr Collar.inr_mem_range Collar.inr_mem_range))).2
    (D.covers x)

private lemma paired_inl (L : CollaredManifold X R) (B : CollaredManifold X' R') (x y : X) :
    ((C.sum D).collars (L.sum B)).embeddings.Paired (inl x) (inl y) ↔
      (C.collars L).embeddings.Paired x y := by
  constructor
  · rintro ⟨a|a,h,k⟩; exact ⟨a,Sum.inl_injective h, Sum.inl_injective k⟩; cases h
  rintro ⟨a, rfl, rfl⟩; exact ⟨inl a, rfl, rfl⟩

private lemma paired_inr (L : CollaredManifold X R) (B : CollaredManifold X' R') (x y : X') :
    ((C.sum D).collars (L.sum B)).embeddings.Paired (inr x) (inr y) ↔
      (D.collars B).embeddings.Paired x y := by
  constructor
  · rintro ⟨a|a,h,k⟩; cases h; exact ⟨a,Sum.inr_injective h, Sum.inr_injective k⟩
  rintro ⟨a, rfl, rfl⟩; exact ⟨inr a, rfl, rfl⟩

private lemma not_paired_inl_inr (L : CollaredManifold X R) (B : CollaredManifold X' R') (x y) :
    ¬ (((C.sum D).collars (L.sum B)).embeddings.Paired (inl x) (inr y) ∨
        ((C.sum D).collars (L.sum B)).embeddings.Paired (inr y) (inl x)) := by
  rintro (⟨a|a,h,k⟩|⟨a|a,h,k⟩); cases k; cases h; cases h; cases k

variable {C D} {L : CollaredManifold X R} {K : CollaredManifold X' R'} {M : CollaredManifold Y E}
  {N : CollaredManifold Y' E'}
  {f : X → Y} {g : X' → Y'}
namespace SmoothGluing
variable (P : C.SmoothGluing L M f) (Q : D.SmoothGluing K N g)
include P Q
lemma isGluing_sum : ((C.sum D).collars (L.sum K)).embeddings.IsGluing (Sum.map f g) := by
  constructor
  · exact (P.model.closed.sumMap Q.model.closed).isQuotientMap
      (P.model.quotientMap.continuous.sumMap Q.model.quotientMap.continuous)
      (Sum.map_surjective.mpr ⟨P.model.quotientMap.surjective, Q.model.quotientMap.surjective⟩)
  rintro (x|x) (y|y) <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    P.model.eq_iff, Q.model.eq_iff, DisjointEmbeddings.identified_iff, paired_inl, paired_inr, false_or]
  · exact (iff_false_intro (not_paired_inl_inr C D L K x y)).symm
  · exact (iff_false_intro fun h => not_paired_inl_inr C D L K y x h.symm).symm

def sum : (C.sum D).SmoothGluing (L.sum K) (M.sum N) (Sum.map f g) := by
  let link : (T.sum T').X × Band → _ := Sum.map P.tube Q.tube ∘ Homeomorph.sumProdDistrib
  refine ⟨isGluing_sum P Q, ?_, Sum.map P.innerMap Q.innerMap, link, ?_, ?_,
      SmoothStructure.LocalDiffeo.sum _ _ P.innerMap_local Q.innerMap_local,
       SmoothStructure.localDiffeo_of_sum_prod T.atlas T'.atlas bandAtlas link
         (SmoothStructure.LocalDiffeo.comp P.tube_local (SmoothStructure.localDiffeo_inl M.inner.domain.atlas N.inner.domain.atlas))
         (SmoothStructure.LocalDiffeo.comp Q.tube_local (SmoothStructure.localDiffeo_inr M.inner.domain.atlas N.inner.domain.atlas))⟩
  · rintro ⟨x|x,t⟩
    exact congrArg inl (P.map_freeCollar (x, t)); exact congrArg inr (Q.map_freeCollar (x, t))
  · rintro (x|x)
    exact congrArg inl (P.map_innerMap x); exact congrArg inr (Q.map_innerMap x)
  rintro ⟨x|x,t⟩
  · rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact (congrArg inl ((P.map_tube _).trans ((C.collars L).pos P.model (x, t)))).trans
        ((DisjointCollars.pos _ (isGluing_sum P Q) (inl x, t)).symm)
    exact (congrArg inl ((P.map_tube _).trans ((C.collars L).neg (x, t)))).trans
        ((DisjointCollars.neg ((C.sum D).collars (L.sum K)) (f := Sum.map f g) (inl x, t)).symm)
  · rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact (congrArg inr ((Q.map_tube _).trans ((D.collars K).pos Q.model (x, t)))).trans
        ((DisjointCollars.pos _ (isGluing_sum P Q) (inr x, t)).symm)
    exact (congrArg inr ((Q.map_tube _).trans ((D.collars K).neg (x, t)))).trans
        ((DisjointCollars.neg ((C.sum D).collars (L.sum K)) (f := Sum.map f g) (inr x, t)).symm)

end SmoothGluing
end BoundaryPairing
end

end OAI.Geometry.Manifold.Gluing

/-! Clear a short **positive width** around every joined pair. The shrinking retraction acts
identically on the prescribed collar framing coordinates except for depth. -/

namespace OAI.Geometry.Manifold.Gluing.BoundaryPairing

open Set TopologicalSpace _root_.Topology Function Filter _root_.Manifold CollarShift
open Sum (inl inr)
open scoped ContDiff
noncomputable section
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {n : ℕ} {R T E : OpenManifold n}
variable (B : BoundaryPairing R T E) (L : CollaredManifold M R)

def paired := Sum.elim B.left B.right

lemma paired_local : (T.atlas.sum T.atlas).LocalDiffeo R.atlas B.paired :=
  SmoothStructure.localDiffeo_of_sum _ _ _ B.left_local B.right_local

private lemma closed_paired : IsClosedEmbedding B.paired := by
  apply IsClosedEmbedding.sumElim B.closed_left B.closed_right
  rintro (x|x) (y|y) k
  · exact congrArg _ (B.closed_left.injective k)
  · exact (B.left_ne_right x y k).elim
  · exact (B.left_ne_right y x k.symm).elim
  exact congrArg _ (B.closed_right.injective k)

def pairedCollar : Collar (T.X ⊕ T.X) M :=
  restrictCollar L (T := T.sum T) B.paired B.closed_paired B.paired_local

abbrev pushIn := (B.pairedCollar L).pushIn

lemma pushIn_not_seams (x : M) : B.pushIn L x ∉ (B.collars L).embeddings.seams := by
  rintro (⟨t,H⟩|⟨t,H⟩)
  exact (B.pairedCollar L).pushIn_not_boundary ⟨inl t, H⟩; exact (B.pairedCollar L).pushIn_not_boundary ⟨inr t, H⟩

lemma pushIn_free (t : E.X) (x : Half) :
    B.pushIn L ((B.freeCollar L).map (t, x)) = (B.freeCollar L).map (t, x) := by
  apply (B.pairedCollar L).reparam_off
  rintro ⟨⟨v|v,y⟩,e⟩
  · exact B.left_ne_free v t (congrArg Prod.fst (L.collar.emb.injective e))
  · exact B.right_ne_free v t (congrArg Prod.fst (L.collar.emb.injective e))

lemma pushIn_paired (K : T.X ⊕ T.X) (u : Half) :
    B.pushIn L (L.collar.map (B.paired K, u)) = L.collar.map (B.paired K, shift u) :=
  (B.pairedCollar L).pushIn_apply K u

lemma pushIn_left (x : T.X × Half) :
    B.pushIn L ((B.collars L).a.map x) = (B.collars L).a.map (x.1, shift x.2) :=
  B.pushIn_paired L (inl x.1) x.2

lemma pushIn_right (x : T.X × Half) :
    B.pushIn L ((B.collars L).b.map x) = (B.collars L).b.map (x.1, shift x.2) :=
  B.pushIn_paired L (inr x.1) x.2

lemma pushIn_mem_inner (x : L.inner.domain.X) : B.pushIn L (L.inner.f x) ∈ range L.inner.f := by
  apply (L.mem_inner_iff _).2
  by_cases k : L.inner.f x ∈ range (B.pairedCollar L).map
  · obtain ⟨⟨u, t⟩, e⟩ := k
    rw [pushIn, ← e, (B.pairedCollar L).pushIn_apply]
    exact fun H => shift_ne_zero t (L.collar.mem_boundary_iff.1 H)
  rw [pushIn, Collar.pushIn, (B.pairedCollar L).reparam_off (p := shift) k]; exact L.inner_not_boundary x

def innerPush : L.inner.domain.X → L.inner.domain.X :=
  L.inner.pull (B.pushIn L ∘ L.inner.f) (B.pushIn_mem_inner L)

lemma map_innerPush (x) : L.inner.f (B.innerPush L x) = B.pushIn L (L.inner.f x) :=
  L.inner.map_pull ..

variable [CompactSpace T.X] [T2Space M]

theorem local_innerPush :
    L.inner.domain.atlas.LocalDiffeo L.inner.domain.atlas (B.innerPush L) := by
  intro x
  by_cases k : L.inner.f x ∈ range (B.pairedCollar L).map
  · obtain ⟨⟨u, w⟩, e⟩ := k
    have h (a : T.X ⊕ T.X) (w : OpenUnit) :
        B.innerPush L (L.innerCollar (B.paired a, w)) = L.innerCollar (B.paired a, toPositive (posBand w)) := by
      apply L.inner.open_emb.injective
      rw [B.map_innerPush, L.map_innerCollar, L.map_innerCollar]; exact B.pushIn_paired L a _
    let f := L.innerCollar ∘ Prod.map B.paired id
    have g : ((T.atlas.sum T.atlas).prod unitIntervalAtlas).LocalDiffeo L.inner.domain.atlas f :=
      SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod B.paired_local unitIntervalAtlas.id_local) L.collar_local
    have E : w ≠ 0 := by
      intro I; subst w; exact L.inner_not_boundary x ⟨_, e⟩
    obtain ⟨w, rfl⟩ := Band.exists_toHalf E
    have j : f (u, w) = x :=
      L.inner.open_emb.injective ((L.map_innerCollar (B.paired u, w)).trans e)
    rw [← j]
    apply SmoothStructure.LocalDiffeoAt.cancel_right (g (u, w))
    rw [show B.innerPush L ∘ f = f ∘ Prod.map id (toPositive ∘ posBand) from funext fun x => h x.1
        x.2]
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
        (T.atlas.sum T.atlas).id_local
      (SmoothStructure.LocalDiffeo.comp localDiffeo_posBand toPositive_local)) g _
  refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (L.inner.domain.atlas.id_local x) ?_
  filter_upwards [L.inner.open_emb.continuous.continuousAt (x := x)
      ((B.pairedCollar L).reparam_eventuallyEq_id k shift_eq_self)] with x hx
  exact L.inner.open_emb.injective (show L.inner.f x = L.inner.f (B.innerPush L x) from
    hx.symm.trans (B.map_innerPush L x).symm)

end

end OAI.Geometry.Manifold.Gluing.BoundaryPairing

namespace OAI.Geometry.Manifold.Gluing.BoundaryPairing

open Function Set _root_.Topology TopologicalSpace Filter CollarShift _root_.Manifold
open scoped ContDiff
open Sum (inl inr)
noncomputable section
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {n : ℕ}
  {R T E : OpenManifold n} (C : BoundaryPairing R T E) (L : CollaredManifold M R)

def insertCylinder : BoundaryPairing (R.sum (Cylinder.boundary T)) (T.sum T) E := by
  let Rto : R.atlas.LocalDiffeo (R.sum (Cylinder.boundary T)).atlas inl :=
    SmoothStructure.localDiffeo_inl R.atlas (Cylinder.boundary T).atlas
  let Pto : (Cylinder.boundary T).atlas.LocalDiffeo (R.sum (Cylinder.boundary T)).atlas inr :=
    SmoothStructure.localDiffeo_inr R.atlas (Cylinder.boundary T).atlas
  refine ofEmbeddings (T := T.sum T) (Sum.elim (inl ∘ C.left) (inr ∘ inr))
    (Sum.elim (inr ∘ inl) (inl ∘ C.right)) (inl ∘ C.free)
    (SmoothStructure.localDiffeo_of_sum T.atlas T.atlas (R.sum (Cylinder.boundary T)).atlas (SmoothStructure.LocalDiffeo.comp C.left_local Rto)
      (show T.atlas.LocalDiffeo (R.sum (Cylinder.boundary T)).atlas ((inr (α := R.X)) ∘ inr) from
        SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr T.atlas T.atlas) Pto))
    (SmoothStructure.localDiffeo_of_sum T.atlas T.atlas (R.sum (Cylinder.boundary T)).atlas (show T.atlas.LocalDiffeo (R.sum (Cylinder.boundary T)).atlas (inr ∘ inl) from SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl T.atlas T.atlas) Pto)
      (SmoothStructure.LocalDiffeo.comp C.right_local Rto)) (SmoothStructure.LocalDiffeo.comp C.free_local Rto) ?_ ?_
    (Sum.inl_injective.comp C.closed_free.injective) ?_ ?_ ?_ ?_
  · rintro (x|x) (y|y) h
    exact congrArg inl (C.closed_left.injective (Sum.inl_injective h)); cases h; cases h; exact Sum.inr_injective h
  · rintro (x|x) (y|y) h
    exact Sum.inr_injective h; cases h; cases h; exact congrArg inr (C.closed_right.injective (Sum.inl_injective h))
  · rintro (x|x) (y|y) h; cases h; exact C.left_ne_right x y (Sum.inl_injective h); exact Sum.inl_ne_inr (Sum.inr_injective h.symm); cases h
  · rintro (x|x) y h; exact C.left_ne_free x y (Sum.inl_injective h); cases h
  · rintro (x|x) y h; cases h; exact C.right_ne_free x y (Sum.inl_injective h)
  rintro (x|(x|x))
  · rcases C.covers x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
    exact Or.inl ⟨inl x, rfl⟩; exact Or.inr (Or.inl ⟨inr x, rfl⟩); exact Or.inr (Or.inr ⟨x, rfl⟩)
  · exact Or.inr (Or.inl ⟨inl x, rfl⟩)
  exact Or.inl ⟨inr x, rfl⟩

abbrev withCylinder (L : CollaredManifold M R) (T : OpenManifold n) := L.sum (Cylinder.manifold T)

variable {C L}

variable (C L) (f : M → N) in
def cylinderMap : Cylinder.Space T → N := (C.collars L).tube (f := f) ∘ Prod.map id rescale

variable (C L) (f : M → N) in
def extendedMap := Sum.elim (f ∘ C.pushIn L) (cylinderMap C L f)

variable {f : M → N} (P : (C.collars L).embeddings.IsGluing f)
include P

theorem cylinderMap_injective : Injective (cylinderMap C L f) :=
  ((C.collars L).tube_injective P).comp (injective_id.prodMap rescale_injective)

private lemma pushIn_injective : Injective (f ∘ C.pushIn L) :=
  fun _ _ e => (C.pairedCollar L).pushIn_injective (P.injective_off_seam (C.pushIn_not_seams L _) e)

omit P [TopologicalSpace N] in
private lemma cylinderMap_left (x : T.X) :
    cylinderMap C L f (x, ClosedBand.left 0) = f (C.pushIn L ((C.collars L).embeddings.p x)) := by
  change (C.collars L).tube (f := f) (x, rescale (ClosedBand.left 0)) = _
  rw [rescale_left]; refine ((C.collars L).neg (f := f) (x, minHeight)).trans (congrArg f ?_)
  have h := (C.pushIn_left L (x, 0)).symm; dsimp only [Prod.fst, Prod.snd] at h; rwa [shift_zero] at h

private lemma cylinderMap_right (x : T.X) :
    cylinderMap C L f (x, ClosedBand.right 0) = f (C.pushIn L ((C.collars L).embeddings.q x)) := by
  change (C.collars L).tube (f := f) (x, rescale (ClosedBand.right 0)) = _
  rw [rescale_right]; refine ((C.collars L).pos P (x, minHeight)).trans (congrArg f ?_)
  have h := (C.pushIn_right L (x, 0)).symm; dsimp only [Prod.fst, Prod.snd] at h; rwa [shift_zero] at h

private lemma overlap_endpoints {x : T.X} {y : ClosedBand} {p}
    (h : cylinderMap C L f (x, y) = f (C.pushIn L p)) :
    y = ClosedBand.left 0 ∧ p = (C.collars L).embeddings.p x ∨ y = ClosedBand.right 0 ∧ p =
      (C.collars L).embeddings.q x := by
  rcases Band.pos_or_neg (rescale y) with ⟨v,e⟩|⟨v,e⟩
  · change (C.collars L).tube (f := f) (x, rescale y) = _ at h
    rw [← e, show (C.collars L).tube (f := f) (x, Band.pos v) = _ from
      (show (C.collars L).tube (f := f) (x, Band.pos v) = f ((C.collars L).b.map (x, v)) from
        (C.collars L).pos P (x, v))] at h
    have k := P.injective_off_seam (C.pushIn_not_seams L p) h.symm

    have H : (C.pairedCollar L).map (inr x, v) ∈ range (C.pushIn L) := ⟨_, k⟩
    have w : v = minHeight :=
      le_antisymm ((pos_mem_range_rescale _).1 ⟨_, e.symm⟩) ((C.pairedCollar L).pushIn_range H)
    subst v; obtain rfl : y = ClosedBand.right 0 := rescale_injective (e.symm.trans rescale_right.symm)
    exact Or.inr ⟨rfl, (pushIn_injective P) ((h.symm.trans
      ((show (C.collars L).tube (f := f) (x, Band.pos minHeight) = f ((C.collars L).b.map (x, minHeight)) from
        (C.collars L).pos P (x, minHeight)).symm)).trans
        (by rw [← rescale_right]; exact cylinderMap_right P x))⟩
  · have h' := h
    change (C.collars L).tube (f := f) (x, rescale y) = _ at h'
    rw [← e] at h'
    have k : C.pushIn L p = (C.collars L).a.map (x, v) :=
      P.injective_off_seam (C.pushIn_not_seams L p) (h'.symm.trans ((C.collars L).neg (x, v)))
    have w : v = minHeight := le_antisymm ((neg_mem_range_rescale _).1 ⟨_, e.symm⟩)
      ((C.pairedCollar L).pushIn_range (x := inl x) ⟨_, k⟩)
    subst v; obtain rfl : y = ClosedBand.left 0 := rescale_injective (e.symm.trans rescale_left.symm)
    exact Or.inl ⟨rfl, pushIn_injective P (h.symm.trans (cylinderMap_left (f := f) (C := C)
            (L := L) x))⟩

lemma extendedMap_eq_iff (x y : M ⊕ Cylinder.Space T) :
    extendedMap C L f x = extendedMap C L f y ↔ ((insertCylinder C).collars
        (withCylinder L T)).embeddings.Identified x y := by
  constructor
  · intro e; rcases x with x|⟨x,t⟩ <;> rcases y with y|⟨y,u⟩
    · rw [pushIn_injective P (show (f ∘ C.pushIn L) x = _ from e)]; exact .refl _
    · rcases overlap_endpoints P (p:=x) (x:=y) (y:=u) e.symm with ⟨h,k⟩|⟨h,k⟩ <;> subst h <;> subst k
      exact .forward (inl _); exact .backward (inr _)
    · rcases overlap_endpoints P (p:=y) (x:=x) (y:=t) e with ⟨h,k⟩|⟨h,k⟩ <;> subst h <;> subst k
      exact .backward (inl _); exact .forward (inr _)
    · rw [cylinderMap_injective P (show cylinderMap C L f (x, t) = _ from e)]; exact .refl _
  have s (x : (T.sum T).X) :
      extendedMap C L f (((insertCylinder C).collars (withCylinder L T)).embeddings.p x) =
        extendedMap C L f (((insertCylinder C).collars (withCylinder L T)).embeddings.q x) := by
    rcases x with x|x; exact (cylinderMap_left (f:=f) (C:=C) (L:=L) x).symm; exact cylinderMap_right P x
  intro h; cases h with
  | refl => rfl
  | forward => exact s _
  | backward => exact (s _).symm

lemma extendedMap_surjective : Surjective (extendedMap C L f) := by
  intro x; obtain ⟨x, rfl⟩ := P.quotientMap.surjective x
  by_cases h : x ∈ range (C.pairedCollar L).map
  · obtain ⟨⟨i,t⟩,rfl⟩ := h; rcases le_total minHeight t with h|h
    · obtain ⟨t, rfl⟩ := mem_range_shift t h; exact ⟨inl ((C.pairedCollar L).map (i, t)),
          congrArg f ((C.pairedCollar L).pushIn_apply _ _)⟩
    rcases i with i|i
    · obtain ⟨y, e⟩ := (neg_mem_range_rescale t).2 h; exact ⟨inr (i, y), (congrArg (fun t => (C.collars L).tube (f := f) (i, t)) e).trans
        ((C.collars L).neg (i, t))⟩
    obtain ⟨y, e⟩ := (pos_mem_range_rescale t).2 h; exact ⟨inr (i, y), (congrArg (fun t => (C.collars L).tube (f := f) (i, t)) e).trans
        ((C.collars L).pos P (i, t))⟩
  exact ⟨inl x, congrArg f ((C.pairedCollar L).reparam_off h shift)⟩

theorem isGluing_extendedMap [CompactSpace M] [CompactSpace T.X] [T2Space M] :
    ((insertCylinder C).collars (withCylinder L T)).embeddings.IsGluing (extendedMap C L f) := by
  have := P.hausdorff
  have k : Continuous (extendedMap C L f) :=
    (P.quotientMap.continuous.comp (C.pairedCollar L).continuous_pushIn).sumElim (((C.collars L).isOpenEmbedding_tube P).continuous.comp
      (continuous_id.prodMap continuous_rescale))
  exact ⟨k.isClosedMap.isQuotientMap k (extendedMap_surjective P), extendedMap_eq_iff P⟩

namespace SmoothGluing
omit P
variable {N' : CollaredManifold N E} (S : C.SmoothGluing L N' f) [CompactSpace M] [CompactSpace T.X]
  [T2Space M]

def insertCylinder :
    (BoundaryPairing.insertCylinder C).SmoothGluing (withCylinder L T) N' (extendedMap C L f) := by
  let hookL := Prod.map (id (α := T.X)) leftShift
  let hookR := Prod.map (id (α := T.X)) rightShift
  let g : (T.sum T).X × Band → N'.inner.domain.X :=
    Sum.elim (S.tube ∘ hookL) (S.tube ∘ hookR) ∘ Homeomorph.sumProdDistrib
  let D := (BoundaryPairing.insertCylinder C).collars (withCylinder L T)
  let E := (extendedMap C L f)
  have K := isGluing_extendedMap S.model
  refine ⟨K, fun x => ?_, Sum.elim (S.innerMap ∘ C.innerPush L) (S.tube ∘
        Prod.map id (rescale ∘ ClosedBand.into)), g, ?_, ?_,
    SmoothStructure.localDiffeo_of_sum L.inner.domain.atlas (T.atlas.prod bandAtlas) N'.inner.domain.atlas
      (SmoothStructure.LocalDiffeo.comp (C.local_innerPush L) S.innerMap_local)
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod T.atlas.id_local rescale_local) S.tube_local),
    SmoothStructure.localDiffeo_of_sum_prod T.atlas T.atlas bandAtlas g
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod T.atlas.id_local leftShift_local) S.tube_local)
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod T.atlas.id_local rightShift_local) S.tube_local)⟩
  ·
    exact (S.map_freeCollar x).trans (congrArg f (C.pushIn_free L x.1 x.2)).symm
  · rintro (x|x)
    · exact (S.map_innerMap _).trans (congrArg f (C.map_innerPush L x))
    exact S.map_tube _
  rintro ⟨x|x,t⟩
  · change N'.inner.f (S.tube (hookL (x, t))) = _
    rw [S.map_tube]; change (C.collars L).tube (f := f) (x, leftShift t) = _
    rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [leftShift_pos]; exact ((D.pos K (inl x, t)).symm)
    rw [leftShift_neg]
    exact ((C.collars L).neg (x, shift t)).trans ((congrArg f (C.pushIn_left L (x, t))).symm.trans
        (D.neg (f := E) (inl x, t)).symm)
  · change N'.inner.f (S.tube (hookR (x, t))) = _
    rw [S.map_tube]; change (C.collars L).tube (f := f) (x, rightShift t) = _
    rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [rightShift_pos]
      exact ((C.collars L).pos S.model (x, shift t)).trans
        ((congrArg f (C.pushIn_right L (x, t))).symm.trans
        ((D.pos K (inr x, t)).symm))
    rw [rightShift_neg]
    exact ((D.neg (f := E) (inr x, t)).symm)

end SmoothGluing
end

end OAI.Geometry.Manifold.Gluing.BoundaryPairing

/-! Here the boundary is already sorted into the attaching/pair groupings. -/

namespace OAI.Geometry.Manifold.Gluing.BoundaryPairing

open Set _root_.Topology TopologicalSpace _root_.Manifold Function CollarShift
open scoped ContDiff
noncomputable section
variable {n : ℕ} {T : OpenManifold n} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
open Sum (inl inr)

variable {A : SmoothStructure Y (n+1)} (L : CollaredManifold X (T.sum T)) {f : X → Y}

def cylinderGluing (i : (double T).SmoothGluing L (CollaredManifold.ofBoundaryless A) f) [T2Space X]
    [CompactSpace X] [CompactSpace T.X] :
    SmoothGluing (L.sum (Cylinder.manifold T)) (double (T.sum T))
      (CollaredManifold.ofBoundaryless A) (extendedMap (double T) L f) := by
  let K := ((T.sum T).sum (Cylinder.boundary T))
  have h :
      (double (T.sum T)).Compatible (insertCylinder (double T)) (reflDiffeo K)
        (reflDiffeo (T.sum T)) (reflDiffeo (OpenManifold.empty n)) := by
    constructor
    · rintro (x|x); exact Or.inl ⟨rfl,rfl⟩; exact Or.inr ⟨rfl,rfl⟩
    intro x; exact Empty.elim x
  exact h.transfer (CollaredManifold.PreservesCollar.refl _) i.insertCylinder
    (CollaredManifold.PreservesCollar.refl _)

end

end OAI.Geometry.Manifold.Gluing.BoundaryPairing

/-! Boundary coordinates of the pipes *framed by the designated legs*. This is the body of
slots, with over and under passages distinguished and heights assigned in the canonical
interval. -/

namespace OAI.Geometry.Manifold.Gluing.PairedCylinder

open Filter Function Set _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
open Sum (inl inr)
open BoundaryPairing (SmoothGluing reflDiffeo)
noncomputable section
variable {n : ℕ} {R T : OpenManifold n}
variable (C : BoundaryPairing R T (OpenManifold.empty n))

-- Pair vertices of the pipe.
def boundaryDiffeo : (Cylinder.boundary T).atlas.Diffeo R.atlas := by
  have L : (Cylinder.boundary T).atlas.LocalDiffeo R.atlas C.paired := C.paired_local
  refine IsLocalDiffeomorph.diffeomorphOfBijective L ⟨?_, ?_⟩
  · rintro (x|x) (y|y) e
    exact congrArg inl (C.closed_left.injective e); exact (C.left_ne_right x y e).elim
    exact (C.left_ne_right y x e.symm).elim; exact congrArg inr (C.closed_right.injective e)
  intro x; rcases C.covers x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  exact ⟨inl x, rfl⟩; exact ⟨inr x, rfl⟩; exact x.elim

def manifold : CollaredManifold (Cylinder.Space T) R :=
  (Cylinder.manifold T).transfer (boundaryDiffeo C) (Homeomorph.refl _)

lemma preservesCollar :
    (Cylinder.manifold T).PreservesCollar (manifold C) (boundaryDiffeo C) (Homeomorph.refl _) :=
  CollaredManifold.transfer_preservesCollar ..

lemma left_collar (x y) : (manifold C).collar.map (C.left x, y) = (x, ClosedBand.left y) :=
  ((preservesCollar C).map_collar (inl x) y).symm

lemma right_collar (x y) : (manifold C).collar.map (C.right x, y) = (x, ClosedBand.right y) :=
  ((preservesCollar C).map_collar (inr x) y).symm

lemma compatible :
    C.insertCylinder.Compatible (BoundaryPairing.double R) (SmoothStructure.sumCongr _ _
        (reflDiffeo R) (boundaryDiffeo C))
    (boundaryDiffeo C) (reflDiffeo (OpenManifold.empty n)) := by
  constructor
  · rintro (x|x)
    · exact Or.inl ⟨rfl, rfl⟩
    exact Or.inr ⟨rfl, rfl⟩
  intro x; exact x.elim

variable {C} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {P : CollaredManifold X R} {A : SmoothStructure Y (n+1)}
variable {f : X ⊕ Cylinder.Space T → Y}

def gluingData (W : C.insertCylinder.SmoothGluing (P.sum (Cylinder.manifold T))
      (CollaredManifold.ofBoundaryless A) f) :
    (BoundaryPairing.double R).SmoothGluing (P.sum (manifold C)) (CollaredManifold.ofBoundaryless A)
      f := by
  let h := (Homeomorph.refl X).sumCongr (Homeomorph.refl (Cylinder.Space T))
  have k : h = Homeomorph.refl _ := Homeomorph.ext (by rintro (x|x) <;> rfl)
  have v :
      (P.sum (Cylinder.manifold T)).PreservesCollar (P.sum (manifold C))
        (SmoothStructure.sumCongr _ _ (reflDiffeo R) (boundaryDiffeo C)) (Homeomorph.refl _) :=
    k ▸ (show CollaredManifold.PreservesCollar _ _ _ h from (show P.PreservesCollar P (reflDiffeo R) (Homeomorph.refl _) from CollaredManifold.PreservesCollar.refl P).sum (preservesCollar C))
  exact (compatible C).flip.transfer v.symm W (CollaredManifold.PreservesCollar.refl _)

variable {g : X → Y}
variable (M : C.SmoothGluing P (CollaredManifold.ofBoundaryless A) g) [CompactSpace X] [T2Space X]
  [CompactSpace T.X]

def gluing : CollarGluing P.collar (manifold C).collar Y :=
  BoundaryPairing.collarGluing (gluingData M.insertCylinder)

theorem gluing_smooth : (gluing M).Smooth A := BoundaryPairing.collarGluing_smooth _

end

end OAI.Geometry.Manifold.Gluing.PairedCylinder

namespace OAI.Geometry.Manifold.Gluing

open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open BoundaryPairing (reflDiffeo)
open Cylinder (boundary)
variable {X Y Z X' Y' Z' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z'] {n : ℕ}
    {R B T T' : OpenManifold n}

namespace PairedCylinder
variable (C : BoundaryPairing R T (OpenManifold.empty n))
  (P : BoundaryPairing B T' (OpenManifold.empty n))

private lemma covers (x : R.X) : x ∈ range C.left ∨ x ∈ range C.right := by
  rcases C.covers x with h|h|⟨y,_⟩; exact Or.inl h; exact Or.inr h; exact y.elim

def sumPairing : BoundaryPairing (R.sum B) (T.sum T') (OpenManifold.empty n) := by
  refine BoundaryPairing.ofEmbeddings (E := OpenManifold.empty _) (C.sum P).left
    (C.sum P).right Empty.elim (C.sum P).left_local
    (C.sum P).right_local (fun x : Empty => x.elim) (C.sum P).closed_left.injective (C.sum P).closed_right.injective (fun {x} => x.elim)
    (C.sum P).left_ne_right (fun _ x => x.elim) (fun _ x => x.elim) ?_
  intro x; rcases (C.sum P).covers x with H|H|⟨x|x,-⟩; exact Or.inl H; exact Or.inr (Or.inl H); exact x.elim; exact x.elim

lemma sum_preservesCollar :
    (PairedCylinder.manifold (sumPairing C P)).PreservesCollar ((PairedCylinder.manifold C).sum
        (PairedCylinder.manifold P)) (reflDiffeo _) Homeomorph.sumProdDistrib := by
  -- Transfer has known geometry at all heights, and does not change interior charts.
  refine CollaredManifold.PreservesCollar.certify (g := (Homeomorph.sumProdDistrib :
        (T.X⊕T'.X)× Band ≃ₜ _)) ?_ ?_ ?_
  · rintro (x|x) t
    · rcases PairedCylinder.covers C x with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact (congrArg (fun z : Cylinder.Space (T.sum T') => Homeomorph.sumProdDistrib
              (show (T.X ⊕ T'.X) × ClosedBand from z)) (left_collar (sumPairing C P)
              (inl x) t)).trans (congrArg inl (left_collar C x t).symm)
      exact (congrArg (fun z : (T.X⊕T'.X)× ClosedBand => Homeomorph.sumProdDistrib z)
          (right_collar (sumPairing C P) (inl x) t)).trans (congrArg inl (right_collar C x t).symm)
    rcases PairedCylinder.covers P x with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact (congrArg (fun z : (T.X⊕T'.X)× ClosedBand => Homeomorph.sumProdDistrib z)
          (left_collar (sumPairing C P) (inr x) t)).trans (congrArg inr (left_collar P x t).symm)
    exact (congrArg (fun z : (T.X⊕T'.X)× ClosedBand => Homeomorph.sumProdDistrib z)
        (right_collar (sumPairing C P) (inr x) t)).trans (congrArg inr (right_collar P x t).symm)
  · rintro ⟨x|x,v⟩ <;> rfl
  · exact SmoothStructure.localDiffeo_of_sum_prod T.atlas T'.atlas bandAtlas _
      (SmoothStructure.localDiffeo_inl _ _) (SmoothStructure.localDiffeo_inr _ _)
end PairedCylinder

namespace Corner
variable {K L : OpenManifold n} {P : CollaredManifold X K} {Q : CollaredManifold Y K}
  {P' : CollaredManifold X' L} {Q' : CollaredManifold Y' L}
  (A : Corner Z P Q) (B : Corner Z' P' Q')

def sumCollars : CornerCollars (Z ⊕ Z') (P.sum P').collar (Q.sum Q').collar where
  red := A.red.sum B.red
  blue := A.blue.sum B.blue
  overlap_iff x y t u := by
    constructor
    · intro h; rcases x with x|x <;> rcases y with y|y
      · obtain ⟨x, a, b⟩ := (A.overlap_iff ..).1 (Sum.inl_injective h); exact ⟨inl x, congrArg inl a, congrArg inl b⟩
      · cases h
      · cases h
      obtain ⟨x, a, b⟩ := (B.overlap_iff ..).1 (Sum.inr_injective h); exact ⟨inr x, congrArg inr a, congrArg inr b⟩
    rintro ⟨z,rfl,rfl⟩; rcases z with x|x
    exact congrArg inl (A.toCornerCollars.commutes x u t); exact congrArg inr (B.toCornerCollars.commutes x u t)

private lemma sum_inner_iff (z) :
    z ∈ range (A.inner.sum B.inner).f ↔ z ∉ (A.sumCollars B).faces := by
  rw [CornerCollars.faces]
  rw [show (A.sumCollars B).red.boundary = Sum.map A.red.boundary B.red.boundary from funext (by rintro (x|x) <;> rfl),
    show (A.sumCollars B).blue.boundary = Sum.map A.blue.boundary B.blue.boundary from funext (by rintro (x|x) <;> rfl)]
  rcases z with z|z
  · change inl z ∈ range (Sum.map A.inner.f B.inner.f) ↔ _; rw [mem_union, Collar.inl_mem_range, Collar.inl_mem_range, Collar.inl_mem_range]; exact A.range_iff z
  change inr z ∈ range (Sum.map A.inner.f B.inner.f) ↔ _; rw [mem_union, Collar.inr_mem_range, Collar.inr_mem_range, Collar.inr_mem_range]; exact B.range_iff z

def sum : Corner (Z⊕Z') (P.sum P') (Q.sum Q') := by
  let I := A.inner.sum B.inner; let U := A.sumCollars B
  refine { toCornerCollars := U, inner := I, range_iff := sum_inner_iff A B, red_local := ?_, blue_local := ?_ }
  · let f := I.pull U.innerCollar fun x => (sum_inner_iff A B _).2 (U.innerCollar_not_faces x)
    change ((P.inner.domain.atlas.sum P'.inner.domain.atlas).prod unitIntervalAtlas).LocalDiffeo
      I.domain.atlas f
    apply SmoothStructure.localDiffeo_of_sum_prod
    · erw [show f ∘ Prod.map inl id = Sum.inl ∘ A.innerCollar from funext
          fun x => I.open_emb.injective
        ((I.map_pull (fun x => (sum_inner_iff A B _).2 (U.innerCollar_not_faces x)) (inl x.1, x.2)).trans (congrArg inl (A.map_innerCollar x).symm))]
      exact SmoothStructure.LocalDiffeo.comp A.local_innerCollar
        (SmoothStructure.localDiffeo_inl _ _)
    erw [show f ∘ Prod.map inr id = Sum.inr ∘ B.innerCollar from funext
        fun x => I.open_emb.injective
      ((I.map_pull (fun x => (sum_inner_iff A B _).2 (U.innerCollar_not_faces x)) (inr x.1, x.2)).trans (congrArg inr (B.map_innerCollar x).symm))]
    exact SmoothStructure.LocalDiffeo.comp B.local_innerCollar (SmoothStructure.localDiffeo_inr _ _)
  · have h : ∀ x, U.swap.innerCollar x ∈ range I.f :=
      fun x => (sum_inner_iff A B _).2 (U.faces_swap ▸ U.swap.innerCollar_not_faces x)
    let f := I.pull U.swap.innerCollar h
    change ((Q.inner.domain.atlas.sum Q'.inner.domain.atlas).prod unitIntervalAtlas).LocalDiffeo
      I.domain.atlas f
    apply SmoothStructure.localDiffeo_of_sum_prod
    · erw [show f ∘ Prod.map inl id = Sum.inl ∘ A.swap.innerCollar from funext
          fun x => I.open_emb.injective
        ((I.map_pull h (inl x.1, x.2)).trans (congrArg inl (A.swap.map_innerCollar x).symm))]
      exact SmoothStructure.LocalDiffeo.comp A.swap.local_innerCollar
        (SmoothStructure.localDiffeo_inl _ _)
    erw [show f ∘ Prod.map inr id = Sum.inr ∘ B.swap.innerCollar from funext
        fun x => I.open_emb.injective
      ((I.map_pull h (inr x.1, x.2)).trans (congrArg inr (B.swap.map_innerCollar x).symm))]
    exact SmoothStructure.LocalDiffeo.comp B.swap.local_innerCollar
      (SmoothStructure.localDiffeo_inr _ _)

open PairedCylinder
variable {C : BoundaryPairing K T (OpenManifold.empty n)}
  {R : BoundaryPairing L T' (OpenManifold.empty n)}

def amalgam (A : Corner Z P (PairedCylinder.manifold C))
    (B : Corner Z' P' (PairedCylinder.manifold R)) :
    Corner (Z⊕Z') (P.sum P') (PairedCylinder.manifold (sumPairing C R)) :=
  (A.sum B).changeFaces (CollaredManifold.PreservesCollar.refl (P.sum P')) (sum_preservesCollar C R)

end Corner
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
variable {X Y M N : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
  [TopologicalSpace N]
  {n : ℕ} {A B R T : OpenManifold n} {C : BoundaryPairing A R (OpenManifold.empty n)}
    {D : BoundaryPairing B T (OpenManifold.empty n)}
  {L : CollaredManifold X A} {K : CollaredManifold Y B} {E : SmoothStructure M (n+1)}
    {F : SmoothStructure N (n+1)}
open BoundaryPairing

namespace BoundaryPairing.SmoothGluing
variable {p : X→ M} {q : Y→ N}

def sumClosed (P : C.SmoothGluing L (CollaredManifold.ofBoundaryless E) p)
    (Q : D.SmoothGluing K (CollaredManifold.ofBoundaryless F) q) :
    (PairedCylinder.sumPairing C D).SmoothGluing (L.sum K) (CollaredManifold.ofBoundaryless
        (E.sum F)) (Sum.map p q) := by
  let G := OpenManifold.empty n; let E' := G.sum G
  let v : G.atlas.Diffeo E'.atlas := IsLocalDiffeomorph.diffeomorphOfBijective
    (f:=Sum.inl) (SmoothStructure.localDiffeo_inl G.atlas G.atlas) ⟨Sum.inl_injective,by rintro(x|x) <;> exact x.elim⟩
  have h :
      (PairedCylinder.sumPairing C D).Compatible (C.sum D) (reflDiffeo _) (reflDiffeo _) v := by
    exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun x => x.elim⟩
  apply (show _ from h).transfer (CollaredManifold.PreservesCollar.refl _) (P.sum Q)
    (k := Homeomorph.refl (M⊕N))
  constructor
  · rintro (x|x) <;> exact x.elim
  refine ⟨Diffeomorph.refl ..,?_⟩; rintro (x|x) <;> rfl

end BoundaryPairing.SmoothGluing

def CollaredManifold.PreservesCollar.boundarylessDiffeo (g : M ≃ₜ N)
    (h : (CollaredManifold.ofBoundaryless E).PreservesCollar (CollaredManifold.ofBoundaryless F)
      (reflDiffeo _) g) :
    E.Diffeo F := by
  let e := h.innerDiffeo; have k : (show M → N from e) = g := funext fun x => h.map_innerDiffeo x
  have l : E.LocalDiffeo F g := k ▸ (show E.LocalDiffeo F e from e.isLocalDiffeomorph)
  exact IsLocalDiffeomorph.diffeomorphOfBijective l g.bijective

end

end OAI.Geometry.Manifold.Gluing
