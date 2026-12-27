module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Preservation of limits and colimits
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits HomologicalComplex

namespace BSD.SharedCat.Cell

variable {I : Type*} [Preorder I] (c : Cell I)
  {C : Type*} [Category* C] [Preadditive C]
  (K : Type*) [Category* K]

section tuple

variable {T : Type*} {D : Type*} [Category* D] (F : T → D ⥤ C)

private def tuple : D ⥤ Discrete T ⥤ C where
  obj X := Discrete.functor fun t => (F t).obj X
  map f := Discrete.natTrans fun t => (F _).map f
  map_id _ := by ext; exact (F _).map_id _
  map_comp _ _ := by ext; exact (F _).map_comp _ _

omit [Preadditive C] in
private lemma tuple_limits (h : ∀ t, PreservesLimitsOfShape K (F t)) :
    PreservesLimitsOfShape K (tuple F) :=
  preservesLimitsOfShape_of_evaluation _ _ (fun t => h t.as)

omit [Preadditive C] in
private lemma tuple_colimits (h : ∀ t, PreservesColimitsOfShape K (F t)) :
    PreservesColimitsOfShape K (tuple F) :=
  preservesColimitsOfShape_of_evaluation _ _ (fun t => h t.as)

private lemma lim_colimits [Finite T] [HasLimitsOfShape (Discrete T) C] :
    PreservesColimitsOfShape K (lim (J := Discrete T) (C := C)) := by
  have : HasBiproductsOfShape T C := ⟨fun _ => HasBiproduct.of_hasProduct _⟩
  exact preservesColimitsOfShape_of_natIso HasBiproductsOfShape.colimIsoLim

end tuple

set_option backward.isDefEq.respectTransparency false

section cochain

variable [c.HasCochain C]

private def cochainTuple (n : ℤ) : (I ⥤ C) ⥤ Discrete {i // c.deg i = n} ⥤ C :=
  tuple (fun i => (evaluation I C).obj i)

private def cochainTupleIso (n : ℤ) :
    c.cochainTuple n ⋙ lim ≅ c.cochainFunctor ⋙ eval C _ n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    apply c.π_ext Y
    intro i hi
    change _ = (c.cochainMap f).f n ≫ _
    rw [cochainMap_π]
    unfold π proj
    rw [_root_.dite_eq_left hi, _root_.dite_eq_left hi]
    exact limMap_π ((c.cochainTuple n).map f) ⟨⟨i,hi⟩⟩)


instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (c.cochainFunctor (C := C)) := by
  refine preservesLimitsOfShape_of_eval _ fun n => ?_
  have : PreservesLimitsOfShape K (c.cochainTuple (C := C) n) :=
    tuple_limits _ _ (by intro; infer_instance)
  exact preservesLimitsOfShape_of_natIso (c.cochainTupleIso n)

lemma cochain_preserves_colimits [HasColimitsOfShape K C]
    [∀ n, PreservesColimitsOfShape K
      (lim (J := Discrete {i // c.deg i = n}) (C := C))] :
    PreservesColimitsOfShape K (c.cochainFunctor (C := C)) := by
  refine preservesColimitsOfShape_of_eval _ fun n => ?_

  have : PreservesColimitsOfShape K (c.cochainTuple (C := C) n) :=
    tuple_colimits _ _ (by intro; infer_instance)
  exact preservesColimitsOfShape_of_natIso (c.cochainTupleIso n)

instance [HasFiniteLimits C] : PreservesFiniteLimits (c.cochainFunctor (C := C)) :=
  ⟨fun _ => by infer_instance⟩

lemma cochain_preserves_finite_colimits [HasFiniteColimits C]
    [∀ n, PreservesFiniteColimits
      (lim (J := Discrete {i // c.deg i = n}) (C := C))] :
    PreservesFiniteColimits (c.cochainFunctor (C := C)) :=
  ⟨fun _ => c.cochain_preserves_colimits _⟩

variable [∀ n, Finite {i // c.deg i = n}]

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (c.cochainFunctor (C := C)) := by
  have : ∀ n, PreservesColimitsOfShape K
      (lim (J := Discrete {i // c.deg i = n}) (C := C)) :=
    fun _ => lim_colimits K
  exact c.cochain_preserves_colimits _

instance [HasFiniteColimits C] : PreservesFiniteColimits (c.cochainFunctor (C := C)) :=
  ⟨fun _ => by infer_instance⟩

end cochain

section total

variable [HasLimitsOfShape (Discrete I) C]

private def totalTuple (n : ℤ) : ChDiagram I C ⥤ Discrete I ⥤ C :=
  tuple (fun i => (evaluation I _).obj i ⋙ eval C _ (n - c.deg i))

private def totalTupleIso (n : ℤ) :
    c.totalTuple n ⋙ lim ≅ c.totalFunctor ⋙ eval C _ n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    apply c.totalπ_ext Y
    rintro _ i rfl
    change _ = (c.totalMap f).f n ≫ _
    rw [totalMap_totalπ]
    unfold totalπ
    rw [totalProj_diag, totalProj_diag]
    exact limMap_π ((c.totalTuple n).map f) ⟨i⟩)


instance [HasLimitsOfShape K C] :
    PreservesLimitsOfShape K (c.totalFunctor (C := C)) := by
  refine preservesLimitsOfShape_of_eval _ fun n => ?_
  have : PreservesLimitsOfShape K (c.totalTuple (C := C) n) :=
    tuple_limits _ _ (by intro; infer_instance)
  exact preservesLimitsOfShape_of_natIso (c.totalTupleIso n)

lemma total_preserves_colimits [HasColimitsOfShape K C]
    [PreservesColimitsOfShape K
      (lim (J := Discrete I) (C := C))] :
    PreservesColimitsOfShape K (c.totalFunctor (C := C)) := by
  refine preservesColimitsOfShape_of_eval _ fun n => ?_

  have : PreservesColimitsOfShape K (c.totalTuple (C := C) n) :=
    tuple_colimits _ _ (by intro; infer_instance)
  exact preservesColimitsOfShape_of_natIso (c.totalTupleIso n)

instance [HasFiniteLimits C] : PreservesFiniteLimits (c.totalFunctor (C := C)) :=
  ⟨fun _ => by infer_instance⟩

lemma total_preserves_finite_colimits [HasFiniteColimits C]
    [PreservesFiniteColimits
      (lim (J := Discrete I) (C := C))] :
    PreservesFiniteColimits (c.totalFunctor (C := C)) :=
  ⟨fun _ => c.total_preserves_colimits _⟩

variable [Finite I]

instance [HasColimitsOfShape K C] :
    PreservesColimitsOfShape K (c.totalFunctor (C := C)) := by
  have : PreservesColimitsOfShape K
      (lim (J := Discrete I) (C := C)) :=
    lim_colimits K
  exact c.total_preserves_colimits _

instance [HasFiniteColimits C] : PreservesFiniteColimits (c.totalFunctor (C := C)) :=
  ⟨fun _ => by infer_instance⟩

end total

end BSD.SharedCat.Cell

end OAI.NumberTheory.BirchSwinnertonDyer
