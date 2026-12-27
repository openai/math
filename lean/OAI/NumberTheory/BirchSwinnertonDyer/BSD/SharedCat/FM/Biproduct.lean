module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic

/-!
# Elements of a finite biproduct are tuples
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.FM

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type} {X Y : ι → C} {T : C}

attribute [local instance] Abelian.hasFiniteBiproducts

lemma sum_el [Fintype ι] (x : El (⨁ X)) :
    ∑ i, ap (biproduct.ι X i) (ap (biproduct.π X i) x) = x := by
  simp only [← ap_comp, ← ap_sum, biproduct.total, ap_id]

section
variable [Finite ι]

@[simp]
lemma ap_π_ι_self (i : ι) (x : El (X i)) :
    ap (biproduct.π X i) (ap (biproduct.ι X i) x) = x := by
  rw [← ap_comp, biproduct.ι_π_self, ap_id]

@[simp]
lemma ap_π_ι_ne {i j : ι} (h : i ≠ j) (x : El (X i)) :
    ap (biproduct.π X j) (ap (biproduct.ι X i) x) = 0 := by
  rw [← ap_comp, biproduct.ι_π_ne _ h, ap_zero]

lemma biproduct_ext {x y : El (⨁ X)} (h : ∀ i, ap (biproduct.π X i) x = ap (biproduct.π X i) y) :
    x = y := by
  let := Fintype.ofFinite ι
  simpa only [h, sum_el] using (sum_el x).symm

end

lemma ap_π_sum [Fintype ι] (x : ∀ i, El (X i)) (i : ι) :
    ap (biproduct.π X i) (∑ j, ap (biproduct.ι X j) (x j)) = x i := by
  rw [map_sum, Fintype.sum_eq_single i (fun j h ↦ ap_π_ι_ne h _), ap_π_ι_self]

section
variable [Finite ι]

/-- Elements of a finite biproduct as tuples. -/
def tuple (X : ι → C) : (∀ i, El (X i)) ≃ₗ[R C] El (⨁ X) :=
  letI := Fintype.ofFinite ι
  LinearEquiv.symm
    { toFun := fun x i => ap (biproduct.π X i) x
      invFun := fun y => ∑ i, ap (biproduct.ι X i) (y i)
      left_inv := sum_el
      right_inv := fun y => funext (ap_π_sum y)
      map_add' := fun _ _ => funext (fun _ => map_add ..)
      map_smul' := fun _ _ => funext (fun _ => map_smul ..) }

@[simp]
lemma tuple_symm_apply (x : El (⨁ X)) (i : ι) :
    (tuple X).symm x i = ap (biproduct.π X i) x := rfl

@[simp]
lemma ap_π_tuple (x : ∀ i, El (X i)) (i : ι) :
    ap (biproduct.π X i) (tuple X x) = x i :=
  congrFun ((tuple X).symm_apply_apply x) i

@[simp]
lemma tuple_eta (x : El (⨁ X)) : tuple X (fun i => ap (biproduct.π X i) x) = x :=
  (tuple X).apply_symm_apply x

@[simp]
lemma ap_biproduct_lift (f : ∀ i, T ⟶ X i) (x : El T) :
    ap (biproduct.lift f) x = tuple X (fun i => ap (f i) x) := by
  apply biproduct_ext
  intro i
  rw [ap_π_tuple, ← ap_comp, biproduct.lift_π]

@[simp]
lemma ap_π_map (f : ∀ i, X i ⟶ Y i) (x : El (⨁ X)) (i : ι) :
    ap (biproduct.π Y i) (ap (biproduct.map f) x) = ap (f i) (ap (biproduct.π X i) x) := by
  rw [← ap_comp, biproduct.map_π, ap_comp]

@[simp]
lemma ap_map_tuple (f : ∀ i, X i ⟶ Y i) (x : ∀ i, El (X i)) :
    ap (biproduct.map f) (tuple X x) = tuple Y (fun i => ap (f i) (x i)) := by
  apply biproduct_ext; simp

@[simp]
lemma ap_desc_ι (f : ∀ i, X i ⟶ T) (i : ι) (x : El (X i)) :
    ap (biproduct.desc f) (ap (biproduct.ι X i) x) = ap (f i) x := by
  rw [← ap_comp, biproduct.ι_desc]

end

section
variable [Fintype ι]

lemma tuple_eq_sum (x : ∀ i, El (X i)) : tuple X x = ∑ i, ap (biproduct.ι X i) (x i) := by
  apply biproduct_ext
  intro i
  rw [ap_π_tuple, ap_π_sum]

lemma ap_desc_tuple (f : ∀ i, X i ⟶ T) (x : ∀ i, El (X i)) :
    ap (biproduct.desc f) (tuple X x) = ∑ i, ap (f i) (x i) := by
  rw [tuple_eq_sum, map_sum]
  simp only [ap_desc_ι]

lemma ap_biproduct_desc (f : ∀ i, X i ⟶ T) (x : El (⨁ X)) :
    ap (biproduct.desc f) x = ∑ i, ap (f i) (ap (biproduct.π X i) x) :=
  (congrArg (ap _) (tuple_eta x).symm).trans (ap_desc_tuple f _)

variable {κ : Type} [Finite κ] {Z : κ → C}

lemma ap_π_matrix (f : ∀ i j, X i ⟶ Z j) (x : El (⨁ X)) (j : κ) :
    ap (biproduct.π Z j) (ap (biproduct.matrix f) x) =
      ∑ i, ap (f i j) (ap (biproduct.π X i) x) := by
  rw [← ap_comp, biproduct.matrix_π, ap_biproduct_desc]

lemma ap_matrix_tuple (f : ∀ i j, X i ⟶ Z j) (x : ∀ i, El (X i)) :
    ap (biproduct.matrix f) (tuple X x) = tuple Z (fun j => ∑ i, ap (f i j) (x i)) := by
  apply biproduct_ext; intro; simp only [ap_π_tuple, ap_π_matrix]

end

end BSD.SharedCat.FM

end OAI.NumberTheory.BirchSwinnertonDyer
