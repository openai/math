import OAI.Geometry.Manifold.Gluing.CornerGluing

/-!
Collar-preserving equivalences transport smooth structures on interiors and are stable under
products and disjoint unions.
-/

namespace OAI.Geometry.Manifold.Gluing

open Set _root_.Topology TopologicalSpace Function _root_.Manifold
open scoped ContDiff
noncomputable section
variable {M X X' Y Y' Z Z' K T V : Type} [TopologicalSpace M]
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace K] [TopologicalSpace T]
  {n m : ℕ}
variable {R B S A : OpenManifold n}

namespace Collar
-- Conjugacy includes both topology and collar shape.
def change (F : Collar T X) (α : K ≃ₜ T) (β : X ≃ₜ M) : Collar K M where
  map := β ∘ F.map ∘ Prod.map α id
  emb := β.isOpenEmbedding.comp (F.emb.comp (α.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  closed := by
    change IsClosed (range ((β ∘ F.boundary) ∘ α))
    rw [range_comp, α.surjective.range_eq, image_univ, range_comp]
    exact β.isClosedMap _ F.isClosedEmbedding_boundary.isClosed_range

end Collar
namespace CollaredManifold

structure PreservesCollar (P : CollaredManifold X R) (Q : CollaredManifold Y B)
    (e : R.atlas.Diffeo B.atlas) (f : X ≃ₜ Y) :
    Prop where
  map_collar : ∀ x t, f (P.collar.map (x, t)) = Q.collar.map (e x, t)
  exists_innerDiffeo : ∃ g : P.inner.domain.atlas.Diffeo Q.inner.domain.atlas, ∀ x, Q.inner.f (g x) = f (P.inner.f x)

namespace PreservesCollar
variable {P : CollaredManifold X R} {Q : CollaredManifold Y B} {e : R.atlas.Diffeo B.atlas}
  {f : X ≃ₜ Y} (J : P.PreservesCollar Q e f)
include J
lemma map_boundary (x) : f (P.collar.boundary x) = Q.collar.boundary (e x) := J.map_collar x 0

lemma symm : Q.PreservesCollar P e.symm f.symm := by
  refine ⟨fun x t => f.injective ?_, ?_⟩
  · rw [Homeomorph.apply_symm_apply, J.map_collar, Diffeomorph.apply_symm_apply]
  obtain ⟨g, h⟩ := J.exists_innerDiffeo
  refine ⟨g.symm, fun x => f.injective ?_⟩
  rw [← h, Homeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]

lemma trans {U : CollaredManifold Z S} {e' : B.atlas.Diffeo S.atlas} {f' : Y ≃ₜ Z}
    (D : Q.PreservesCollar U e' f') :
    P.PreservesCollar U (e.trans e') (f.trans f') := by
  refine ⟨fun x t => (congrArg f' (J.map_collar x t)).trans (D.map_collar (e x) t), ?_⟩
  obtain ⟨g, h⟩ := J.exists_innerDiffeo; obtain ⟨a, b⟩ := D.exists_innerDiffeo
  exact ⟨g.trans a, fun x => (b (g x)).trans (congrArg f' (h x))⟩

omit J in
lemma refl (P : CollaredManifold X R) :
    P.PreservesCollar P (Diffeomorph.refl ..) (Homeomorph.refl X) :=
  ⟨fun _ _ => rfl, Diffeomorph.refl .., fun _ => rfl⟩

def innerDiffeo := J.exists_innerDiffeo.choose

lemma map_innerDiffeo (x) : Q.inner.f (J.innerDiffeo x) = f (P.inner.f x) :=
  J.exists_innerDiffeo.choose_spec _

omit J in
theorem certify (h : ∀ x t, f (P.collar.map (x, t)) = Q.collar.map (e x, t))
    {g : P.inner.domain.X → Q.inner.domain.X} (i : ∀ x, Q.inner.f (g x) = f (P.inner.f x))
    (v : P.inner.domain.atlas.LocalDiffeo Q.inner.domain.atlas g) : P.PreservesCollar Q e f := by
  have a : Injective g :=
    fun x y k => P.inner.open_emb.injective (f.injective (by rw [← i, ← i, k]))
  have b : Surjective g := by
    intro y; obtain ⟨x, E⟩ := f.surjective (Q.inner.f y); obtain ⟨w, H⟩ := (P.mem_inner_iff x).2 (show x ∉ range P.collar.boundary from by
      rintro ⟨t, rfl⟩; exact Q.inner_not_boundary y ⟨_, (h t 0).symm.trans E⟩)
    exact ⟨w, Q.inner.open_emb.injective ((i w).trans ((congrArg f H).trans E))⟩
  exact ⟨h, (IsLocalDiffeomorph.diffeomorphOfBijective v ⟨a, b⟩), i⟩

end PreservesCollar

def transfer (P : CollaredManifold X R) (e : R.atlas.Diffeo B.atlas) (f : X ≃ₜ Y) :
    CollaredManifold Y B := by
  let S := P.collar.change e.symm.toHomeomorph f
  let I : Patch Y (n+1) := ⟨P.inner.domain, f ∘ P.inner.f, f.isOpenEmbedding.comp P.inner.open_emb⟩
  have equiv (x t) : f (P.collar.map (x, t)) = S.map (e x, t) := by
    change _ = f (P.collar.map (e.symm (e x), t)); rw [Diffeomorph.symm_apply_apply]
  have v (x) : x ∈ range I.f ↔ x ∉ range S.boundary := by
    obtain ⟨x, rfl⟩ := f.surjective x
    rw [show f x ∈ range I.f ↔ x ∈ range P.inner.f from by
      change _ ∈ range (f ∘ P.inner.f) ↔ _; rw [range_comp, f.injective.mem_set_image]]
    rw [P.mem_inner_iff]
    apply not_congr; constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, (equiv w 0).symm⟩
    · rintro ⟨w, e⟩; exact ⟨_, f.injective e⟩
  refine ⟨S, I, v, ?_⟩
  rw [show I.pull S.inside _ = P.innerCollar ∘ Prod.map e.symm id by
    funext x; apply I.open_emb.injective
    rw [I.map_pull]
    exact (congrArg f (P.map_innerCollar (e.symm x.1, x.2))).symm]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod e.symm.isLocalDiffeomorph
      unitIntervalAtlas.id_local) P.collar_local

lemma transfer_preservesCollar (P : CollaredManifold X R) (e : R.atlas.Diffeo B.atlas)
    (f : X ≃ₜ Y) :
    P.PreservesCollar (P.transfer e f) e f := by
  apply PreservesCollar.certify (P := P) (Q := P.transfer e f) (g := id)
  · intro x t; exact congrArg (fun w => f (P.collar.map (w, t))) (Diffeomorph.symm_apply_apply e x).symm
  · exact fun _ => rfl
  exact P.inner.domain.atlas.id_local

end CollaredManifold

namespace Corner
variable {P : CollaredManifold X R} {Q : CollaredManifold Y R} {P' : CollaredManifold X' B}
  {Q' : CollaredManifold Y' B}
  (D : Corner M P' Q') {e : R.atlas.Diffeo B.atlas} {f : X ≃ₜ X'} {g : Y ≃ₜ Y'}
  (U : P.PreservesCollar P' e f) (V : Q.PreservesCollar Q' e g)

def changeFaceCollars : CornerCollars M P.collar Q.collar where
  red := D.red.change f (Homeomorph.refl M)
  blue := D.blue.change g (Homeomorph.refl M)
  overlap_iff x y t u := by
    change D.red.map (f x, t) = D.blue.map (g y, u) ↔ _
    rw [D.overlap_iff]; constructor
    · rintro ⟨l, i, j⟩; obtain ⟨l, rfl⟩ := e.surjective l
      exact ⟨_, f.injective ((U.map_collar l u).trans i), g.injective ((V.map_collar l t).trans j)⟩
    · rintro ⟨l, rfl, rfl⟩; exact ⟨_, (U.map_collar ..).symm, (V.map_collar ..).symm⟩

lemma faces_change : (D.changeFaceCollars U V).faces = D.toCornerCollars.faces := by
  change range (D.red.boundary ∘ f) ∪ range (D.blue.boundary ∘ g) = _
  rw [range_comp, range_comp, f.surjective.range_eq, g.surjective.range_eq, image_univ, image_univ]; rfl

include U in
lemma local_changeFaces (h : P.inner.domain.X × OpenUnit → D.inner.domain.X) (k : ∀ x,
    D.inner.f (h x) = D.red.map (f (P.inner.f x.1), toHalf x.2)) :
    (P.inner.domain.atlas.prod unitIntervalAtlas).LocalDiffeo D.inner.domain.atlas h := by
  rw [show h = D.innerCollar ∘ Prod.map U.innerDiffeo id by
    funext x; apply D.inner.open_emb.injective
    rw [k]
    exact (congrArg (fun t => D.red.map (t, toHalf x.2)) (U.map_innerDiffeo x.1).symm).trans
      (D.map_innerCollar (U.innerDiffeo x.1, x.2)).symm]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
      U.innerDiffeo.isLocalDiffeomorph unitIntervalAtlas.id_local) D.red_local

def changeFaces : Corner M P Q where
  toCornerCollars := D.changeFaceCollars U V
  inner := D.inner
  range_iff x := by rw [D.range_iff,D.faces_change]
  red_local := D.local_changeFaces U _ (fun x => D.inner.map_pull ..)
  blue_local := D.swap.local_changeFaces V _ (fun x => D.inner.map_pull ..)

end Corner
end

end OAI.Geometry.Manifold.Gluing

/-! ## Two disconnected body pieces, with all collars -/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology _root_.Manifold Function
open scoped ContDiff
noncomputable section
variable {X Y A B N Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N] [TopologicalSpace Z] {n m : ℕ}

namespace SmoothStructure
variable (R : SmoothStructure X n) (S : SmoothStructure Y n)

private def inlPatch : Patch (X ⊕ Y) n := ⟨⟨X, R⟩, Sum.inl, IsOpenEmbedding.inl⟩

private def inrPatch : Patch (X ⊕ Y) n := ⟨⟨Y, S⟩, Sum.inr, IsOpenEmbedding.inr⟩

def sumAtlas : PatchAtlas (X ⊕ Y) n Bool where
  patch t := t.rec (inlPatch R) (inrPatch S)
  onto x := by cases x; exact ⟨false,_,rfl⟩; exact ⟨true,_,rfl⟩
  agrees := by
    rintro (_ | _) (_| _)
    · exact (inlPatch R).compatible_self
    · exact fun x y h => (Sum.inl_ne_inr h).elim
    · exact fun x y h => (Sum.inl_ne_inr h.symm).elim
    · exact (inrPatch S).compatible_self

def sum := (sumAtlas R S).atlas

lemma localDiffeo_inl : R.LocalDiffeo (R.sum S) Sum.inl := (sumAtlas R S).localDiffeo false

lemma localDiffeo_inr : S.LocalDiffeo (R.sum S) Sum.inr := (sumAtlas R S).localDiffeo true

lemma localDiffeo_of_sum {f : X ⊕ Y → A} (T : SmoothStructure A m)
    (L : R.LocalDiffeo T (f ∘ Sum.inl))
    (K : S.LocalDiffeo T (f ∘ Sum.inr)) : (R.sum S).LocalDiffeo T f :=
  fun t => by
    cases t
    · exact LocalDiffeoAt.cancel_right (localDiffeo_inl R S _) (L _)
    exact LocalDiffeoAt.cancel_right (localDiffeo_inr R S _) (K _)

lemma LocalDiffeo.sum {f : X → A} {g : Y → B} {C : SmoothStructure A m} {D : SmoothStructure B m}
    (h : R.LocalDiffeo C f) (k : S.LocalDiffeo D g) :
    (R.sum S).LocalDiffeo (C.sum D) (Sum.map f g) :=
  localDiffeo_of_sum R S _ (LocalDiffeo.comp h (localDiffeo_inl C D))
    (LocalDiffeo.comp k (localDiffeo_inr C D))

lemma localDiffeo_of_sum_prod {P : SmoothStructure B m} {u : ℕ} (T : SmoothStructure N u)
    (f : (X ⊕ Y) × N → B)
    (h : (R.prod T).LocalDiffeo P (f ∘ Prod.map Sum.inl id)) (k : (S.prod T).LocalDiffeo P
        (f ∘ Prod.map Sum.inr id)) :
    ((R.sum S).prod T).LocalDiffeo P f := by
  rintro ⟨x|y,t⟩
  · exact LocalDiffeoAt.cancel_right (LocalDiffeo.prod (localDiffeo_inl R S) T.id_local (x, t))
      (h _)
  exact LocalDiffeoAt.cancel_right (LocalDiffeo.prod (localDiffeo_inr R S) T.id_local (y, t)) (k _)

def sumCongr {T : SmoothStructure A n} {U : SmoothStructure B n} (e : R.Diffeo T) (f : S.Diffeo U) :
    (R.sum S).Diffeo (T.sum U) where
  toEquiv := e.toEquiv.sumCongr f.toEquiv
  contMDiff_toFun := IsLocalDiffeomorph.contMDiff (LocalDiffeo.sum _ _ e.isLocalDiffeomorph f.isLocalDiffeomorph)
  contMDiff_invFun := IsLocalDiffeomorph.contMDiff (LocalDiffeo.sum _ _ e.symm.isLocalDiffeomorph f.symm.isLocalDiffeomorph)

def ofIsEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] (n : ℕ) : SmoothStructure X n :=
  PatchAtlas.atlas (ι := Empty) ⟨(fun x => x.elim), isEmptyElim, fun x => x.elim⟩

end SmoothStructure
namespace OpenManifold

def sum (A B : OpenManifold n) : OpenManifold n := ⟨A.X ⊕ B.X, A.atlas.sum B.atlas⟩

abbrev empty (n : ℕ) : OpenManifold n := ⟨Empty, SmoothStructure.ofIsEmpty Empty n⟩

end OpenManifold

namespace Collar
variable (P : Collar X A) (Q : Collar Y B)

def sumProd := Sum.map P.map Q.map ∘ (Homeomorph.sumProdDistrib : (X ⊕ Y) × Half ≃ₜ _)

theorem isOpenEmbedding_sumMap {f : X → A} {g : Y → B} (P : IsOpenEmbedding f)
    (Q : IsOpenEmbedding g) :
    IsOpenEmbedding (Sum.map f g) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (P.continuous.sumMap Q.continuous)
    (Sum.map_injective .. |>.mpr ⟨P.injective, Q.injective⟩) (P.isOpenMap.sumMap Q.isOpenMap)

def sum : Collar (X ⊕ Y) (A ⊕ B) := by
  refine ⟨P.sumProd Q, (isOpenEmbedding_sumMap P.emb Q.emb).comp
      Homeomorph.sumProdDistrib.isOpenEmbedding, ?_⟩
  rw [show P.sumProd Q ∘ zeroSection = Sum.map P.boundary Q.boundary from funext (by rintro (_|_) <;> rfl)]
  exact (P.isClosedEmbedding_boundary.isClosedMap.sumMap
      Q.isClosedEmbedding_boundary.isClosedMap).isClosed_range

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B] in
lemma inl_mem_range {f : X → A} {g : Y → B} {x : A} :
    Sum.inl x ∈ range (Sum.map f g) ↔ x ∈ range f := by
  constructor
  · rintro ⟨y|y,h⟩; exact ⟨y,Sum.inl_injective h⟩; cases h
  rintro ⟨x, rfl⟩; exact ⟨Sum.inl x, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B] in
lemma inr_mem_range {f : X → A} {g : Y → B} {x : B} :
    Sum.inr x ∈ range (Sum.map f g) ↔ x ∈ range g := by
  constructor
  · rintro ⟨y|y,h⟩; cases h; exact ⟨y, Sum.inr_injective h⟩
  rintro ⟨x, rfl⟩; exact ⟨Sum.inr x, rfl⟩

end Collar

namespace Patch

def sum (P : Patch X n) (Q : Patch Y n) : Patch (X ⊕ Y) n :=
  ⟨P.domain.sum Q.domain, Sum.map P.f Q.f, Collar.isOpenEmbedding_sumMap P.open_emb Q.open_emb⟩

end Patch

variable {R S : OpenManifold n} (P : CollaredManifold X R) (Q : CollaredManifold Y S)
namespace CollaredManifold

def sum : CollaredManifold (X ⊕ Y) (R.sum S) := by
  let s := P.collar.sum Q.collar
  let i := P.inner.sum Q.inner
  have H : s.boundary = Sum.map P.collar.boundary Q.collar.boundary := funext (by rintro (_|_) <;> rfl)
  have l : ∀ x, x ∈ range i.f ↔ x ∉ range s.boundary := by
    rw [H]; rintro (x|y)
    · exact Iff.trans Collar.inl_mem_range ((P.mem_inner_iff _).trans
          (not_congr Collar.inl_mem_range.symm))
    exact Iff.trans Collar.inr_mem_range ((Q.mem_inner_iff _).trans
        (not_congr Collar.inr_mem_range.symm))
  let k := i.pull s.inside fun x => (l _).2 (s.inside_away x)
  refine ⟨s, i, l, ?_⟩
  change ((R.atlas.sum S.atlas).prod unitIntervalAtlas).LocalDiffeo i.domain.atlas k
  apply SmoothStructure.localDiffeo_of_sum_prod
  · rw [show k ∘ Prod.map Sum.inl id = Sum.inl ∘ P.innerCollar by
      funext x; apply i.open_emb.injective; change i.f (k (Sum.inl x.1, x.2)) = _
      exact (i.map_pull _ (Sum.inl x.1, x.2)).trans (congrArg Sum.inl (P.map_innerCollar x).symm)]
    exact SmoothStructure.LocalDiffeo.comp P.innerCollar_local
      (SmoothStructure.localDiffeo_inl P.inner.domain.atlas Q.inner.domain.atlas)
  · rw [show k ∘ Prod.map Sum.inr id = Sum.inr ∘ Q.innerCollar by
      funext x; apply i.open_emb.injective; change i.f (k (Sum.inr x.1, x.2)) = _
      exact (i.map_pull _ (Sum.inr x.1, x.2)).trans (congrArg Sum.inr (Q.map_innerCollar x).symm)]
    exact SmoothStructure.LocalDiffeo.comp Q.innerCollar_local
      (SmoothStructure.localDiffeo_inr P.inner.domain.atlas Q.inner.domain.atlas)

def ofBoundaryless (A : SmoothStructure X (n+1)) : CollaredManifold X (OpenManifold.empty n) where
  collar := {
    map := fun x => x.1.elim
    emb := IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology (fun {x} => x.1.elim)
      (fun s _ => by rw [Set.image_eq_empty.mpr (eq_empty_of_isEmpty _)]; exact isOpen_empty)
    closed := by rw [Set.range_eq_empty]; exact isClosed_empty }
  inner := ⟨⟨X, A⟩, id, IsOpenEmbedding.id⟩
  mem_inner_iff x := iff_of_true (mem_range_self (f := id) x) (fun ⟨y, _⟩ => Empty.elim y)
  collar_local x := x.1.elim

end CollaredManifold
end

end OAI.Geometry.Manifold.Gluing

/-! Squares and collars from products. -/

namespace OAI.Geometry.Manifold.Gluing

open Set TopologicalSpace _root_.Topology _root_.Manifold Function
open scoped ContDiff

noncomputable section
variable {M N X Y Z : Type} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n m d : ℕ}
variable {A : OpenManifold n} {B : OpenManifold m}
namespace SmoothStructure

def prodAssoc (R : SmoothStructure X n) (S : SmoothStructure Y m) (T : SmoothStructure Z d) :
    ((R.prod S).prod T).Diffeo (R.prod (S.prod T)) := by
  refine (show Diffeomorph ((R.I.prod S.I).prod T.I) (R.I.prod (S.I.prod T.I)) _ _ ∞ from ?_)
  exact {
    toEquiv := _root_.Equiv.prodAssoc X Y Z
    contMDiff_toFun :=
      (contMDiff_fst.comp contMDiff_fst).prodMk ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
    contMDiff_invFun :=
      (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd) }

def prodComm (R : SmoothStructure X n) (S : SmoothStructure Y m) : (R.prod S).Diffeo (S.prod R) :=
  Diffeomorph.prodComm R.I S.I X Y ∞

def swapLast (R : SmoothStructure X n) (S : SmoothStructure Y m) (T : SmoothStructure Z d) :
    ((R.prod S).prod T).Diffeo ((R.prod T).prod S) := by
  -- Last two factors have not necessarily the same model space.
  refine (show Diffeomorph ((R.I.prod S.I).prod T.I) ((R.I.prod T.I).prod S.I) _ _ ∞ from ?_)
  exact {
    toEquiv := _root_.Equiv.mk (fun x => ((x.1.1, x.2), x.1.2)) (fun x => ((x.1.1, x.2), x.1.2)) (fun _ => rfl) (fun _ => rfl)
    contMDiff_toFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk (contMDiff_snd.comp contMDiff_fst)
    contMDiff_invFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk (contMDiff_snd.comp contMDiff_fst) }
end SmoothStructure
namespace Collar
/-- Attach to the product of a smooth space and an ordinary collar body. -/
def prodRight (R : Collar X M) (N : Type) [TopologicalSpace N] : Collar (X × N) (M × N) where
  map x := (R.map (x.1.1, x.2), x.1.2)
  emb := (R.emb.prodMap IsOpenEmbedding.id).comp <|
    ((Homeomorph.prodAssoc X N (Half:Type)).trans (((Homeomorph.refl X).prodCongr <|
      Homeomorph.prodComm N (Half : Type)).trans (Homeomorph.prodAssoc ..).symm)).isOpenEmbedding
  closed := (R.isClosedEmbedding_boundary.prodMap IsClosedEmbedding.id).isClosed_range

def prodLeft (M : Type) [TopologicalSpace M] (R : Collar Y N) : Collar (M × Y) (M × N) where
  map x := (x.1.1, R.map (x.1.2, x.2))
  emb := (IsOpenEmbedding.id.prodMap R.emb).comp (Homeomorph.prodAssoc ..).isOpenEmbedding
  closed := (IsClosedEmbedding.id.prodMap R.isClosedEmbedding_boundary).isClosed_range

lemma prodRight_boundary (R : Collar X M) (N : Type) [TopologicalSpace N] (x : M × N) :
    x ∈ range (R.prodRight N).boundary ↔ x.1 ∈ range R.boundary :=
  ⟨by rintro ⟨u, rfl⟩; exact mem_range_self _, fun ⟨a, h⟩ => ⟨(a, x.2), Prod.ext h rfl⟩⟩

lemma prodLeft_boundary (M : Type) [TopologicalSpace M] (R : Collar Y N) (x : M × N) :
    x ∈ range (prodLeft M R).boundary ↔ x.2 ∈ range R.boundary :=
  ⟨by rintro ⟨u, rfl⟩; exact mem_range_self _, fun ⟨a, h⟩ => ⟨(x.1, a), Prod.ext rfl h⟩⟩

end Collar
namespace Patch

def identity (B : OpenManifold m) : Patch B.X m := ⟨B, id, IsOpenEmbedding.id⟩

def prod (P : Patch X n) (Q : Patch Y m) : Patch (X × Y) (n+m) :=
  ⟨P.domain.prod Q.domain, Prod.map P.f Q.f, P.open_emb.prodMap Q.open_emb⟩

lemma prod_range (P : Patch X n) (Q : Patch Y m) (x : X × Y) :
    x ∈ range (P.prod Q).f ↔ x.1 ∈ range P.f ∧ x.2 ∈ range Q.f := by
  change _ ∈ range (Prod.map P.f Q.f) ↔ _; rw [range_prodMap]; rfl

end Patch
namespace CollaredManifold
variable (P : CollaredManifold M A)

def prodLeft (A : OpenManifold n) (P : CollaredManifold N B) :
    CollaredManifold (A.X × N) (A.prod B) := by
  let s := Collar.prodLeft A.X P.collar; let i := (Patch.identity A).prod P.inner
  have l : ∀ x, x ∈ range i.f ↔ x ∉ range s.boundary := by
    intro x
    exact (Patch.prod_range (Patch.identity A) P.inner x).trans
      ((and_iff_right (mem_range_self (f := id) x.1)).trans
      ((P.mem_inner_iff _).trans (not_congr (P.collar.prodLeft_boundary A.X x).symm)))
  refine ⟨s, i, l, ?_⟩
  have H : i.pull s.inside (fun x => (l _).2 (s.inside_away x)) =
      Prod.map (id (α := A.X)) P.innerCollar ∘ SmoothStructure.prodAssoc A.atlas B.atlas unitIntervalAtlas := by
    funext x; apply i.open_emb.injective; rw [i.map_pull]
    exact Prod.ext rfl (P.map_innerCollar (x.1.2, x.2)).symm
  change ((A.atlas.prod B.atlas).prod unitIntervalAtlas).LocalDiffeo i.domain.atlas
    (i.pull s.inside (fun x => (l _).2 (s.inside_away x)))
  rw [H]; exact SmoothStructure.LocalDiffeo.comp
    (show _ from (SmoothStructure.prodAssoc A.atlas B.atlas unitIntervalAtlas).isLocalDiffeomorph)
    (SmoothStructure.LocalDiffeo.prod A.atlas.id_local P.innerCollar_local)

end CollaredManifold
end

end OAI.Geometry.Manifold.Gluing

namespace OAI.Geometry.Manifold.Gluing

open Function Set TopologicalSpace _root_.Topology _root_.Manifold
open scoped ContDiff
noncomputable section
variable {M M' X X' Y Y' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] {n m : ℕ}
variable {A A' : OpenManifold n} {C C' : OpenManifold m}

namespace SmoothStructure

def prodCongr {P : SmoothStructure M n} {Q : SmoothStructure M' n} {S : SmoothStructure X m}
    {T : SmoothStructure X' m}
    (f : P.Diffeo Q) (g : S.Diffeo T) : (P.prod S).Diffeo (Q.prod T) where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  contMDiff_toFun := IsLocalDiffeomorph.contMDiff (LocalDiffeo.prod f.isLocalDiffeomorph g.isLocalDiffeomorph)
  contMDiff_invFun := IsLocalDiffeomorph.contMDiff (LocalDiffeo.prod f.symm.isLocalDiffeomorph g.symm.isLocalDiffeomorph)

end SmoothStructure

namespace CollaredManifold.PreservesCollar
variable {P : CollaredManifold X A} {Q : CollaredManifold Y A'} {e : A.atlas.Diffeo A'.atlas}
  {f : X ≃ₜ Y} (F : P.PreservesCollar Q e f)
include F
lemma prodLeft (α : C.atlas.Diffeo C'.atlas) :
    (P.prodLeft C).PreservesCollar (Q.prodLeft C') (SmoothStructure.prodCongr α e)
      (Homeomorph.prodCongr α.toHomeomorph f) :=
  { map_collar := fun _ _ => Prod.ext rfl (F.map_collar ..)
    exists_innerDiffeo := ⟨SmoothStructure.prodCongr α F.innerDiffeo, fun _ => Prod.ext rfl (F.map_innerDiffeo _)⟩ }

lemma sum {C C' : OpenManifold n} {R : CollaredManifold X' C} {T : CollaredManifold Y' C'}
    {d : C.atlas.Diffeo C'.atlas} {g : X' ≃ₜ Y'}
    (h : R.PreservesCollar T d g) : (P.sum R).PreservesCollar (Q.sum T)
      (SmoothStructure.sumCongr _ _ e d) (Homeomorph.sumCongr f g) := by
  constructor
  · rintro (x|x) t; exact congrArg Sum.inl (F.map_collar x t); exact congrArg Sum.inr (h.map_collar x t)
  refine ⟨SmoothStructure.sumCongr _ _ F.innerDiffeo h.innerDiffeo, ?_⟩
  rintro (x|x); exact congrArg Sum.inl (F.map_innerDiffeo x); exact congrArg Sum.inr (h.map_innerDiffeo x)

end CollaredManifold.PreservesCollar
end

end OAI.Geometry.Manifold.Gluing
