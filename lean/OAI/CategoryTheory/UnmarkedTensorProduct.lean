import OAI.CategoryTheory.DG.MarkedTensor

/-!
Forgetting the marking in the tensor product of categories respects the associator and the braid.
-/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open _root_.CategoryTheory Category MonoidalCategory BraidedCategory DG
open OAI.Algebra.BigradedComplex BigradedDG

attribute [local irreducible] Cochain.coh BigradedDG.tensor

namespace DG.MarkedDG
open _root_.OAI.CategoryTheory.DG.DGCat DGCat.TensorUnit

lemma route_fst (X Y : DG.DGCat) (y : Y.Obj) :
    (ρ_ X).inv ≫ (𝟙 X ⊗ₘ (Y.marked.dg.scalar y)) =
      X.marked.dg.leftFactor Y.marked.dg y := by
  refine OAI.CategoryTheory.DGCat.DGFunctor.ext' rfl fun i j => heq_of_eq (CochainMap.eq_of_apply_eq fun a => ?_)
  let p : 𝟙_ DG.DGCat ⟶ Y := Y.marked.dg.scalar y
  change Tensor.map ((X.marked.dg.homComplex i j).id) (p.map () ())
    ((rightUnitorIso (X.marked.dg.homComplex i j)).inv a) = _
  erw [rightUnitor_inv, Tensor.map_prod]
  exact congrArg (fun z => (product (X.marked.dg.homComplex i j) (Y.marked.dg.homComplex y y)).e a
      z) (p.map_unit ())

lemma route_snd (X Y : DG.DGCat) (x : X.Obj) :
    (λ_ Y).inv ≫ ((X.marked.dg.scalar x) ⊗ₘ 𝟙 Y) =
      X.marked.dg.rightFactor Y.marked.dg x := by
  refine OAI.CategoryTheory.DGCat.DGFunctor.ext' rfl fun i j => heq_of_eq (CochainMap.eq_of_apply_eq fun a => ?_)
  let p : 𝟙_ DG.DGCat ⟶ X := X.marked.dg.scalar x
  change Tensor.map (p.map () ()) ((Y.marked.dg.homComplex i j).id)
    ((leftUnitorIso (Y.marked.dg.homComplex i j)).inv a) = _
  erw [leftUnitor_inv, Tensor.map_prod]
  exact congrArg (fun z => (product (X.marked.dg.homComplex x x) (Y.marked.dg.homComplex i j)).e z
      a) (p.map_unit ())

lemma strict_fst (X Y : MarkedDG) (y : Y.Obj) :
    strict (X.dg.leftFactor Y.dg y) = (ρ_ X).inv ≫ (𝟙 X ⊗ₘ Y.point y) := by
  erw [← route_fst X.dgCat Y.dgCat y, strict_comp, strict_tensor]; rfl

lemma strict_snd (X Y : MarkedDG) (x : X.Obj) :
    strict (X.dg.rightFactor Y.dg x) = (λ_ Y).inv ≫ (X.point x ⊗ₘ 𝟙 Y) := by
  erw [← route_snd X.dgCat Y.dgCat x, strict_comp, strict_tensor]; rfl

end DG.MarkedDG

namespace BigradedDG.Morita.BundledCategory

variable {S T U V : BundledCategory}

lemma QuasiFunctor.marked_left (F : Bifunctor S T U) (y) :
    (F.left y).underlying.markedMap =
    ((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ T.underlying.indexed.point y)) ≫ F.underlying.markedMap := by
  rw [← MarkedDG.strict_fst]
  rfl

lemma QuasiFunctor.marked_right (F : Bifunctor S T U) (x) :
    (F.right x).underlying.markedMap =
    ((λ_ _).inv ≫ (S.underlying.indexed.point x ⊗ₘ 𝟙 _)) ≫ F.underlying.markedMap := by
  rw [← MarkedDG.strict_snd]
  rfl

abbrev unmarked (S : BundledCategory) : UnmarkedDG := S.underlying.unindexed

abbrev QuasiFunctor.unmarked (F : S ⥤ₕ T) : S.unmarked ⟶ T.unmarked :=
  F.underlying.unmarked

def objectClass (S : BundledCategory) (x : S) : 𝟙_ UnmarkedDG ⟶ S.unmarked :=
  UnmarkedDG.U.map (S.underlying.indexed.point x)

lemma objectClass_iff {x y : S} : S.objectClass x = S.objectClass y ↔ S.Isomorphic x y := by
  rw [objectClass, objectClass, UnmarkedDG.eq_iff]
  exact ⟨fun ⟨_, v⟩ => ⟨(v.representsIso ()).iso⟩, fun ⟨i⟩ =>
    ⟨fun _ => ArrowUnit.ofIso i, MarkedDG.comparison_ground (ArrowUnit.representsIso_ofIso i)⟩⟩

lemma QuasiFunctor.objectClass (F : S ⥤ₕ T) (x : S) :
    S.objectClass x ≫ F.unmarked = T.objectClass (F.obj x) :=
  congrArg UnmarkedDG.U.map
    (show S.underlying.indexed.point x ≫ F.underlying.markedMap = _ from MarkedDG.point_ext rfl)

lemma QuasiFunctor.after_unmarked (G : T ⥤ₕ U) (F : S ⥤ₕ T) :
    (G.after F).unmarked = F.unmarked ≫ G.unmarked := rfl

lemma identity_unmarked (S : BundledCategory) : S.identity.unmarked = 𝟙 S.unmarked := rfl

lemma QuasiFunctor.tensor_unmarked (F : S ⥤ₕ U) (G : T ⥤ₕ V) :
    (F.tensor G).unmarked = F.unmarked ⊗ₘ G.unmarked :=
  UnmarkedDG.box ..

lemma QuasiFunctor.left_unmarked (F : Bifunctor S T U) (y) :
    (F.left y).unmarked =
    ((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ T.objectClass y)) ≫ F.unmarked :=
  congrArg UnmarkedDG.U.map (F.marked_left y)

lemma QuasiFunctor.right_unmarked (F : Bifunctor S T U) (x) :
    (F.right x).unmarked =
    ((λ_ _).inv ≫ (S.objectClass x ⊗ₘ 𝟙 _)) ≫ F.unmarked :=
  congrArg UnmarkedDG.U.map (F.marked_right x)

def CohomologyNatIso.ofUnmarked (F G : S ⥤ₕ T) (e : F.unmarked = G.unmarked) :
    CohomologyNatIso F G :=
  .ofDerivedIso F G (UnmarkedDG.eq_iff_bimoduleIso.mp e).some

end BigradedDG.Morita.BundledCategory

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open _root_.CategoryTheory Category MonoidalCategory BraidedCategory DG
open OAI.Algebra.BigradedComplex BigradedDG

attribute [local irreducible] Cochain.coh BigradedDG.tensor

namespace DG.MarkedDG
open ArrowMonoid

private lemma inv_map_tag {X Y : MarkedDG} (e : X ≅ Y) {i j : X.Obj} (x : X.dg.cohomHom i j) :
    tag (e.inv.map (e.hom.map x)) = tag x := by
  rw [← Hom.monoidMap_tag, ← Hom.monoidMap_tag, ← comp_monoidMap, e.hom_inv_id, id_monoidMap]

lemma assoc_pair_inv {X Y Z : MarkedDG} {i j : X.Obj} {k l : Y.Obj} {m n : Z.Obj}
    (x : X.dg.cohomHom i j) (y : Y.dg.cohomHom k l) (z : Z.dg.cohomHom m n) :
    (α_ X Y Z).inv.map (pair x (pair y z)) = pair (pair x y) z := by
  apply tag_inj
  have h := inv_map_tag (α_ X Y Z) (pair (pair x y) z)
  rw [assoc_pair] at h
  exact h

variable {X Y : MarkedDG} {i j : X.Obj} {k l : Y.Obj}

lemma pair_add_left (x x' : X.dg.cohomHom i j) (y : Y.dg.cohomHom k l) :
    pair (x+x') y = pair x y + pair x' y := by
  rw [pair, tensorClass, map_add, LinearMap.add_apply]; rfl

lemma pair_add_right (x : X.dg.cohomHom i j) (y y' : Y.dg.cohomHom k l) :
    pair x (y+y') = pair x y + pair x y' :=
  map_add (Morita.crossProduct x) y y'

lemma swap_pair_free {x : X.dg.cohomHom i j} {y : Y.dg.cohomHom k l}
    (g : Morita.Homogeneous 0 x ∨ Morita.Homogeneous 0 y) :
    (swap X Y).hom.map (pair x y) = pair y x := by
  rcases g with g|g
  · induction y using (Y.dg.homComplex k l).coh.cx.toGrading.induction with
    | A _ _ h h' => rw [pair_add_left,pair_add_right,map_add,h,h']
    | H _ _ h => rw [swap_pair g h,zero_koszulSign,one_smul]
  · induction x using (X.dg.homComplex i j).coh.cx.toGrading.induction with
    | A _ _ h h' => rw [pair_add_left,pair_add_right,map_add,h,h']
    | H _ _ h => rw [swap_pair h g,koszulSign_zero,one_smul]

end DG.MarkedDG

namespace BigradedDG.Morita.BundledCategory

variable (S T U : BundledCategory)

abbrev braidOp : S.tensorProduct T ⥤ₕ T.tensorProduct S :=
  ⟨_, toQuasiFunctor (β_ S.dgCategory T.dgCategory).hom⟩

abbrev associator : (S.tensorProduct T).tensorProduct U ⥤ₕ S.tensorProduct (T.tensorProduct U) :=
  ⟨_, toQuasiFunctor (α_ S.dgCategory T.dgCategory U.dgCategory).hom⟩

abbrev assocInv : S.tensorProduct (T.tensorProduct U) ⥤ₕ (S.tensorProduct T).tensorProduct U :=
  ⟨_, toQuasiFunctor (α_ S.dgCategory T.dgCategory U.dgCategory).inv⟩

lemma braidOp_unmarked :
    (braidOp S T).unmarked = (β_ S.unmarked T.unmarked).hom := rfl

lemma associator_unmarked :
    (associator S T U).unmarked = (α_ S.unmarked T.unmarked U.unmarked).hom := rfl

lemma assocInv_unmarked :
    (assocInv S T U).unmarked = (α_ S.unmarked T.unmarked U.unmarked).inv := rfl

variable {S T U} {V : BundledCategory} {x x' : S} {y y' : T} {z z' : U}

def tensorHom (a : S.cohomology x x') (b : T.cohomology y y') :
    (S.tensorProduct T).cohomology (x, y) (x', y') :=
  MarkedDG.pair (X := S.underlying.indexed) (Y := T.underlying.indexed) a b

lemma QuasiFunctor.tensor_tensorHom (F : S ⥤ₕ U) (G : T ⥤ₕ V) (a : S.cohomology x x')
    (b : T.cohomology y y') :
    (F.tensor G).mapCohomology (tensorHom a b) = tensorHom (F.mapCohomology a)
      (G.mapCohomology b) :=
  F.tensor_mapCohomology₂ G a b

lemma braidOp_tensorHom {a : S.cohomology x x'} {b : T.cohomology y y'}
    (g : Homogeneous 0 a ∨ Homogeneous 0 b) :
    (braidOp S T).mapCohomology (tensorHom a b) = tensorHom b a :=
  MarkedDG.swap_pair_free (X := S.underlying.indexed) (Y := T.underlying.indexed) g

lemma associator_tensorHom (a : S.cohomology x x') (b : T.cohomology y y') (c : U.cohomology z z') :
    (associator S T U).mapCohomology (tensorHom (tensorHom a b) c) = tensorHom a (tensorHom b c) :=
  MarkedDG.assoc_pair (X := S.underlying.indexed) (Y := T.underlying.indexed)
    (Z := U.underlying.indexed) a b c

lemma assocInv_tensorHom (a : S.cohomology x x') (b : T.cohomology y y') (c : U.cohomology z z') :
    (assocInv S T U).mapCohomology (tensorHom a (tensorHom b c)) = tensorHom (tensorHom a b) c :=
  MarkedDG.assoc_pair_inv (X := S.underlying.indexed) (Y := T.underlying.indexed)
    (Z := U.underlying.indexed) a b c

end BigradedDG.Morita.BundledCategory

end

end OAI.CategoryTheory
