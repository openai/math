module

public import OAI.NumberTheory.Langlands.DG.Arity.Basic
public import OAI.NumberTheory.Langlands.DG.DGCat.Biprod
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}

section

variable {C D : Type*} [Category C] [Category D]
  {x : I → C} {y : C} {j : ∀ i, x i ⟶ y} {p : ∀ i, y ⟶ x i}

theorem sums_of_colimit (h : IsColimit (Cofan.mk y j)) : Sums j := by
  intro z
  constructor
  · exact fun _ _ e => h.hom_ext fun ⟨i⟩ => congrFun e i
  · intro k
    exact ⟨h.desc (Cofan.mk z k), funext fun i => h.fac _ ⟨i⟩⟩

theorem prods_of_limit (h : IsLimit (Fan.mk y p)) : Prods p := by
  intro z
  constructor
  · exact fun _ _ e => h.hom_ext fun ⟨i⟩ => congrFun e i
  · intro k
    exact ⟨h.lift (Fan.mk z k), funext fun i => h.fac _ ⟨i⟩⟩

variable (F : C ⥤ D)

theorem sums_of_map [F.Full] [F.Faithful] (s : Sums (fun i => F.map (j i))) : Sums j :=
  sums_of_colimit (isColimitOfReflects F
    ((Cofan.isColimitMapCoconeEquiv F x (Cofan.mk y j)).symm s.colimit))

theorem prods_of_map [F.Full] [F.Faithful] (s : Prods (fun i => F.map (p i))) : Prods p :=
  prods_of_limit (isLimitOfReflects F
    ((Fan.isLimitMapConeEquiv F x (Fan.mk y p)).symm s.limit))

variable [Finite I] [Preadditive C] [Preadditive D] [F.Additive]

theorem Sums.map_finite (s : Sums j) : Sums (fun i => F.map (j i)) :=
  sums_of_colimit (Cofan.isColimitMapCoconeEquiv F x (Cofan.mk y j)
    (isColimitOfPreserves F s.colimit))

theorem Prods.map_finite (s : Prods p) : Prods (fun i => F.map (p i)) :=
  prods_of_limit (Fan.isLimitMapConeEquiv F x (Fan.mk y p)
    (isLimitOfPreserves F s.limit))

end

theorem finite_biprod (C : DGCat) [Stable C] : HasFiniteBiproducts C.Obj :=
  letI : HasFiniteProducts C.Obj := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

variable {C : DGCat} [Stable C] {D : DGCat} [Finite I] (F : C.Obj ⥤ D.Obj) [F.Additive]

theorem sum_image (x : I → C.Obj) (y : D.Obj) (j : ∀ i, F.obj (x i) ⟶ y) (s : Sums j) :
    F.essImage y := by
  let := finite_biprod C
  obtain ⟨e,_⟩ := ((sigma_sums x).map_finite F).iso s
  exact ⟨_, ⟨e⟩⟩

theorem prod_image (x : I → C.Obj) (y : D.Obj) (p : ∀ i, y ⟶ F.obj (x i)) (s : Prods p) :
    F.essImage y := by
  let := finite_biprod C
  obtain ⟨e,_⟩ := ((pi_prods x).map_finite F).iso s
  exact ⟨_, ⟨e⟩⟩

end Arity
end OAI.NumberTheory.Langlands.DG
