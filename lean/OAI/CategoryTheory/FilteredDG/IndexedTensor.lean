import OAI.CategoryTheory.BigradedDG.Morita.PointedCategories
import OAI.CategoryTheory.DG.ProjectiveCofibrations
import OAI.CategoryTheory.FilteredDG.GradedTensorProjection
import OAI.CategoryTheory.FilteredDG.IndexedFiltered
import OAI.CategoryTheory.FilteredDG.TensorProduct

/-!
The tensor product pairs marked objects with the same index and preserves weak equivalences on their
Hom complexes.
-/

/-!
## Symmetric monoidal `IndexedDG`

All structure lifted from `DG.DGCat`.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace IndexedDG
open _root_.CategoryTheory Category MonoidalCategory DG

variable {I J : Type}
variable {X Y Z W : IndexedDG I}

def isoMk (e : X.cat ≅ Y.cat)
    (h : ∀ i, e.hom.obj (X.markedObj i) = Y.markedObj i) :
    X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun i => by
    rw [← h]
    exact congrArg (fun f => f.obj (X.markedObj i)) e.hom_inv_id⟩
  hom_inv_id := ext e.hom_inv_id
  inv_hom_id := ext e.inv_hom_id

private def mul (X Y : IndexedDG I) : IndexedDG I :=
  ⟨X.cat ⊗ Y.cat, fun i => (X.markedObj i, Y.markedObj i)⟩

private def mulMap (f : X ⟶ Y) (g : Z ⟶ W) :
    mul X Z ⟶ mul Y W :=
  ⟨f.underlying ⊗ₘ g.underlying, fun i => Prod.ext (f.preservesMarks i) (g.preservesMarks i)⟩

instance : MonoidalCategory (IndexedDG I) where
  tensorObj := mul
  tensorHom := mulMap
  whiskerLeft X _ _ g := mulMap (𝟙 X) g
  whiskerRight f Y := mulMap f (𝟙 Y)
  tensorUnit := ⟨𝟙_ DG.DGCat, fun _ => ()⟩
  associator X Y Z := isoMk (α_ X.cat Y.cat Z.cat) (fun _ => rfl)
  leftUnitor X := isoMk (λ_ X.cat) (fun _ => rfl)
  rightUnitor X := isoMk (ρ_ X.cat) (fun _ => rfl)
  tensorHom_def f g := ext (tensorHom_def f.underlying g.underlying)
  id_tensorHom_id X Y := ext (id_tensorHom_id X.cat Y.cat)
  tensorHom_comp_tensorHom f g h i :=
    ext (tensorHom_comp_tensorHom f.underlying g.underlying h.underlying i.underlying)
  whiskerLeft_id X Y := ext (whiskerLeft_id X.cat Y.cat)
  id_whiskerRight X Y := ext (id_whiskerRight X.cat Y.cat)
  associator_naturality f g h := ext (associator_naturality f.underlying g.underlying h.underlying)
  leftUnitor_naturality f := ext (leftUnitor_naturality f.underlying)
  rightUnitor_naturality f := ext (rightUnitor_naturality f.underlying)
  pentagon X Y Z W := ext (pentagon X.cat Y.cat Z.cat W.cat)
  triangle X Y := ext (triangle X.cat Y.cat)

instance : BraidedCategory (IndexedDG I) where
  braiding X Y := isoMk (β_ X.cat Y.cat) (fun _ => rfl)
  braiding_naturality_left f Z := ext
    (BraidedCategory.braiding_naturality_left f.underlying Z.cat)
  braiding_naturality_right X _ _ g := ext
    (BraidedCategory.braiding_naturality_right X.cat g.underlying)
  hexagon_forward X Y Z := ext
    (BraidedCategory.hexagon_forward X.cat Y.cat Z.cat)
  hexagon_reverse X Y Z := ext
    (BraidedCategory.hexagon_reverse X.cat Y.cat Z.cat)

instance : SymmetricCategory (IndexedDG I) where
  symmetry X Y := ext (SymmetricCategory.symmetry X.cat Y.cat)

open Functor LaxMonoidal

private def forgetCore : (forget (I := I)).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (comp_id _).trans (id_comp _).symm
  μIso_hom_natural_right _ _ := (comp_id _).trans (id_comp _).symm
  associativity X Y Z := associativity (𝟭 (DG.DGCat))
    ((forget (I := I)).obj X) ((forget (I := I)).obj Y) ((forget (I := I)).obj Z)
  left_unitality X := left_unitality (𝟭 (DG.DGCat)) ((forget (I := I)).obj X)
  right_unitality X := right_unitality (𝟭 (DG.DGCat)) ((forget (I := I)).obj X)

instance : (forget (I := I)).Monoidal := (forgetCore).toMonoidal

instance : (forget (I := I)).Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

private def reindexCore (s : J → I) : (reindex s).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (comp_id _).trans (id_comp _).symm
  μIso_hom_natural_right _ _ := (comp_id _).trans (id_comp _).symm
  associativity X Y Z := associativity (𝟭 (IndexedDG J))
    ((reindex s).obj X) ((reindex s).obj Y) ((reindex s).obj Z)
  left_unitality X := left_unitality (𝟭 (IndexedDG J)) ((reindex s).obj X)
  right_unitality X := right_unitality (𝟭 (IndexedDG J)) ((reindex s).obj X)

instance (s : J → I) : (reindex s).Monoidal := (reindexCore _).toMonoidal

instance (s : J → I) : (reindex s).Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

def markPoint : Under (𝟙_ DG.DGCat) ⥤ IndexedDG Unit where
  obj A := ⟨A.right, fun _ => BigradedDG.Morita.DGAlgebra.marker A⟩
  map f := ⟨f.right, fun _ => BigradedDG.Morita.DGAlgebra.maps_marker f⟩
  map_id _ := ext rfl
  map_comp _ _ := ext rfl

private def markPointCore : (markPoint).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (comp_id _).trans (id_comp _).symm
  μIso_hom_natural_right _ _ := (comp_id _).trans (id_comp _).symm
  associativity X Y Z := associativity (𝟭 (IndexedDG Unit))
    ((markPoint).obj X) ((markPoint).obj Y) ((markPoint).obj Z)
  left_unitality X := left_unitality (𝟭 (IndexedDG Unit)) ((markPoint).obj X)
  right_unitality X := right_unitality (𝟭 (IndexedDG Unit)) ((markPoint).obj X)

instance : (markPoint).Monoidal := (markPointCore).toMonoidal

instance : (markPoint).Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

lemma fiber_tensor (f : X ⟶ Y) (g : Z ⟶ W) (i j : I) :
    (fiber i j).map (f ⊗ₘ g) = (fiber i j).map f ⊗ₘ (fiber i j).map g :=
  DGCat.on_tensor _ _ (f.preservesMarks i) (f.preservesMarks j) (g.preservesMarks i)
    (g.preservesMarks j)

instance : RelativeTensor (IndexedDG I) where
  tensor {_ _ _ _ f g} hf hg :=
    weakEq.mpr (fun i j => by
      rw [fiber_tensor]
      exact WeakEq.tensor (weakEq.mp hf i j) (weakEq.mp hg i j))

lemma endAlgebra_tensor {X Y Z W : IndexedDG Unit} (f : X ⟶ Y) (g : Z ⟶ W) :
    endAlgebra.map (f ⊗ₘ g) = endAlgebra.map f ⊗ₘ endAlgebra.map g :=
  BigradedDG.Morita.DGAlgebra.asChain.map_injective (fiber_tensor f g () ())

private def endAlgebraCore : (endAlgebra).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f Z := by
    simp only [Iso.refl_hom, id_comp, comp_id]
    exact (endAlgebra_tensor f (𝟙 Z)).symm
  μIso_hom_natural_right X g := by
    simp only [Iso.refl_hom, id_comp, comp_id]
    exact (endAlgebra_tensor (𝟙 X) g).symm
  associativity X Y Z := associativity (𝟭 (BigradedDG.Morita.DGAlgebra))
    ((endAlgebra).obj X) ((endAlgebra).obj Y) ((endAlgebra).obj Z)
  left_unitality X := left_unitality (𝟭 (BigradedDG.Morita.DGAlgebra)) ((endAlgebra).obj X)
  right_unitality X := right_unitality (𝟭 (BigradedDG.Morita.DGAlgebra)) ((endAlgebra).obj X)

instance : (endAlgebra).Monoidal := (endAlgebraCore).toMonoidal

instance : (endAlgebra).Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

lemma markPoint_weakEq {A B : Under (𝟙_ DG.DGCat)} (f : A ⟶ B)
    (h : DGCat.QuasiFullyFaithful f.right) :
    WeakEq (markPoint.map f) :=
  (weakEq_endAlgebra _).mp (BigradedDG.Morita.DGAlgebra.endAlg_we h)

end IndexedDG
end

/-!
## Symmetric monoidal `IndexedFiltered`

All structure lifted from `FilteredCat`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace IndexedFiltered
open _root_.CategoryTheory Category MonoidalCategory DG

variable {c : GradingBounds} {I J : Type}
variable {X Y Z W : IndexedFiltered c I}

def isoMk (e : X.filteredCat ≅ Y.filteredCat)
    (h : ∀ i, e.hom.underlying.obj (X.markedObj i) = Y.markedObj i) :
    X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun i => by
    rw [← h]
    exact congrArg (fun f => f.underlying.obj (X.markedObj i)) e.hom_inv_id⟩
  hom_inv_id := ext e.hom_inv_id
  inv_hom_id := ext e.inv_hom_id

private def mul (X Y : IndexedFiltered c I) : IndexedFiltered c I :=
  ⟨X.filteredCat ⊗ Y.filteredCat, fun i => (X.markedObj i, Y.markedObj i)⟩

private def mulMap (f : X ⟶ Y) (g : Z ⟶ W) :
    mul X Z ⟶ mul Y W :=
  ⟨f.underlying ⊗ₘ g.underlying, fun i => Prod.ext (f.preservesMarks i) (g.preservesMarks i)⟩

instance : MonoidalCategory (IndexedFiltered c I) where
  tensorObj := mul
  tensorHom := mulMap
  whiskerLeft X _ _ g := mulMap (𝟙 X) g
  whiskerRight f Y := mulMap f (𝟙 Y)
  tensorUnit := ⟨𝟙_ (FilteredCat c), fun _ => ()⟩
  associator X Y Z := isoMk (α_ X.filteredCat Y.filteredCat Z.filteredCat) (fun _ => rfl)
  leftUnitor X := isoMk (λ_ X.filteredCat) (fun _ => rfl)
  rightUnitor X := isoMk (ρ_ X.filteredCat) (fun _ => rfl)
  tensorHom_def f g := ext (tensorHom_def f.underlying g.underlying)
  id_tensorHom_id X Y := ext (id_tensorHom_id X.filteredCat Y.filteredCat)
  tensorHom_comp_tensorHom f g h i :=
    ext (tensorHom_comp_tensorHom f.underlying g.underlying h.underlying i.underlying)
  whiskerLeft_id X Y := ext (whiskerLeft_id X.filteredCat Y.filteredCat)
  id_whiskerRight X Y := ext (id_whiskerRight X.filteredCat Y.filteredCat)
  associator_naturality f g h := ext (associator_naturality f.underlying g.underlying h.underlying)
  leftUnitor_naturality f := ext (leftUnitor_naturality f.underlying)
  rightUnitor_naturality f := ext (rightUnitor_naturality f.underlying)
  pentagon X Y Z W := ext (pentagon X.filteredCat Y.filteredCat Z.filteredCat W.filteredCat)
  triangle X Y := ext (triangle X.filteredCat Y.filteredCat)

instance : BraidedCategory (IndexedFiltered c I) where
  braiding X Y := isoMk (β_ X.filteredCat Y.filteredCat) (fun _ => rfl)
  braiding_naturality_left f Z := ext
    (BraidedCategory.braiding_naturality_left f.underlying Z.filteredCat)
  braiding_naturality_right X _ _ g := ext
    (BraidedCategory.braiding_naturality_right X.filteredCat g.underlying)
  hexagon_forward X Y Z := ext
    (BraidedCategory.hexagon_forward X.filteredCat Y.filteredCat Z.filteredCat)
  hexagon_reverse X Y Z := ext
    (BraidedCategory.hexagon_reverse X.filteredCat Y.filteredCat Z.filteredCat)

instance : SymmetricCategory (IndexedFiltered c I) where
  symmetry X Y := ext (SymmetricCategory.symmetry X.filteredCat Y.filteredCat)

open Functor LaxMonoidal

private def forgetMarkedWeightZero : (forget (c := c) (I := I)).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (comp_id _).trans (id_comp _).symm
  μIso_hom_natural_right _ _ := (comp_id _).trans (id_comp _).symm
  associativity X Y Z := associativity (𝟭 (FilteredCat c))
    ((forget (c := c) (I := I)).obj X) ((forget (c := c) (I := I)).obj Y) ((forget (c := c) (I := I)).obj Z)
  left_unitality X := left_unitality (𝟭 (FilteredCat c)) ((forget (c := c) (I := I)).obj X)
  right_unitality X := right_unitality (𝟭 (FilteredCat c)) ((forget (c := c) (I := I)).obj X)

instance : (forget (c := c) (I := I)).Monoidal := (forgetMarkedWeightZero).toMonoidal

instance : (forget (c := c) (I := I)).Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

private def reindexMarkedWeightZero (s : J → I) : (reindex (c := c) s).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (comp_id _).trans (id_comp _).symm
  μIso_hom_natural_right _ _ := (comp_id _).trans (id_comp _).symm
  associativity X Y Z := associativity (𝟭 (IndexedFiltered c J))
    ((reindex (c := c) s).obj X) ((reindex (c := c) s).obj Y) ((reindex (c := c) s).obj Z)
  left_unitality X := left_unitality (𝟭 (IndexedFiltered c J)) ((reindex (c := c) s).obj X)
  right_unitality X := right_unitality (𝟭 (IndexedFiltered c J)) ((reindex (c := c) s).obj X)

instance (s : J → I) : (reindex (c := c) s).Monoidal := (reindexMarkedWeightZero _).toMonoidal

instance (s : J → I) : (reindex (c := c) s).Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

def markPoint : Under (𝟙_ (FilteredCat c)) ⥤ IndexedFiltered c Unit where
  obj A := ⟨A.right, fun _ => A.hom.underlying.obj ()⟩
  map f := ⟨f.right, fun _ => congrArg (fun g => g.underlying.obj ()) (Under.w f)⟩
  map_id _ := ext rfl
  map_comp _ _ := ext rfl

private def markPointCore : (markPoint (c := c)).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (comp_id _).trans (id_comp _).symm
  μIso_hom_natural_right _ _ := (comp_id _).trans (id_comp _).symm
  associativity X Y Z := associativity (𝟭 (IndexedFiltered c Unit))
    ((markPoint (c := c)).obj X) ((markPoint (c := c)).obj Y) ((markPoint (c := c)).obj Z)
  left_unitality X := left_unitality (𝟭 (IndexedFiltered c Unit)) ((markPoint (c := c)).obj X)
  right_unitality X := right_unitality (𝟭 (IndexedFiltered c Unit)) ((markPoint (c := c)).obj X)

instance : (markPoint (c := c)).Monoidal := (markPointCore).toMonoidal

instance : (markPoint (c := c)).Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

lemma markPoint_weakEq {A B : Under (𝟙_ (FilteredCat c))} (f : A ⟶ B) (h : WeakEq f.right) :
    WeakEq (markPoint.map f) := IndexedFiltered.weakEq_of h

lemma homotopical_markPoint : Homotopical (markPoint (c := c)) :=
  fun _ _ _ h => markPoint_weakEq _ h

end IndexedFiltered

open DG OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory MonoidalCategory

/-- Raw tensor preserves equivalences. -/
lemma PreservesFiltration.convolution_equivalence {X Y Z W : Cochain} {P : WeightFiltration X}
    {Q : WeightFiltration Y}
    {R : WeightFiltration Z} {S : WeightFiltration W} {f : X ⟶ Y} {g : Z ⟶ W}
    (p : PreservesFiltration P Q f) (q : PreservesFiltration R S g)
    (a : ∀ n, WeakEq (p.stage n)) (b : ∀ n, WeakEq (q.stage n)) :
    ∀ n, WeakEq ((p.convolution q).stage n) := by
  apply (p.convolution q).weakEq_gr.mp
  apply (WeakEq.right (WeakEq.iso (P.grMul R))).mp
  rw [← WeightFiltration.grMul_natural _ _ p q]
  exact WeakEq.comp (WeakEq.tensor (p.weakEq_gr.mpr a) (q.weakEq_gr.mpr b)) (WeakEq.iso _)

/-- `FilteredCat` tensor preserves equivalences at a pair. -/
lemma FilteredCat.weakEq_at_tensor {c : GradingBounds} {A B C D : FilteredCat c}
    (f : A ⟶ B) (g : C ⟶ D) (i j : A.Obj) (k l : C.Obj)
    (a : ∀ n, WeakEq ((f.filteredMap i j).stage n))
    (b : ∀ n, WeakEq ((g.filteredMap k l).stage n)) :
    ∀ n, WeakEq (((f ⊗ₘ g).filteredMap (i, k) (j, l)).stage n) :=
  (tensorTruncation A C (i, k) (j, l)).square_weakEq (tensorTruncation B D _ _)
    (DGCat.on_congr (tensorComparison_natural A C f g).symm (a := (i, k))
        (b := (j, l)) rfl rfl rfl rfl)
    ((f.filteredMap i j).convolution (g.filteredMap k l))
    ((f ⊗ₘ g).filteredMap (i, k) (j, l))
    ((A ⊗ C).fits ..) ((B ⊗ D).fits ..)
    ((f.filteredMap i j).convolution_equivalence _ a b)

namespace IndexedFiltered

instance {c : GradingBounds} {I : Type} : RelativeTensor (IndexedFiltered c I) where
  tensor {_ _ _ _ f g} hf hg :=
    weakEq_markedSubcat.mpr (fun i j => FilteredCat.weakEq_at_tensor f.underlying g.underlying _ _ _ _
      (weakEq_markedSubcat.mp hf i j) (weakEq_markedSubcat.mp hg i j))

end IndexedFiltered

end

end OAI.CategoryTheory.FilteredDG
