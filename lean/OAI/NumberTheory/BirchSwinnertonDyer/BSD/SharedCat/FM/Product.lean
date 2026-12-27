module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic

/-!
# Freyd–Mitchell elements of finite products
-/

public section
noncomputable section

universe v u w

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.FM

variable {C : Type u} [Category.{v} C] [Abelian C]
    {ι : Type w} [Finite ι] (X : ι → C) [HasProduct X]

section FiniteSum
variable [Fintype ι] [DecidableEq ι]

omit [Finite ι] in
lemma total_pi : ∑ i, Pi.π X i ≫ Pi.ι X i = 𝟙 (∏ᶜ X) := by
  apply Pi.hom_ext
  intro j
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, Pi.ι_π]
    simp
  · intro i _ h
    rw [Category.assoc, Pi.ι_π, _root_.dite_eq_right h, comp_zero]
  · simp

omit [Finite ι] in
lemma sum_pi_eta (x : El (∏ᶜ X)) :
    ∑ i, ap (Pi.ι X i) (ap (Pi.π X i) x) = x := by
  simp only [← ap_comp, ← ap_sum, total_pi, ap_id]

end FiniteSum

variable {X}

lemma pi_ext {x y : El (∏ᶜ X)}
    (h : ∀ i, ap (Pi.π X i) x = ap (Pi.π X i) y) : x = y := by
  classical
  let := Fintype.ofFinite ι
  rw [← sum_pi_eta X x, ← sum_pi_eta X y]
  simp only [h]

lemma pi_exists (x : ∀ i, El (X i)) : ∃ y, ∀ i, ap (Pi.π X i) y = x i := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨∑ i, ap (Pi.ι X i) (x i), fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j]
  · rw [← ap_comp, Pi.ι_π]; simp
  · intro i _ h
    rw [← ap_comp, Pi.ι_π, _root_.dite_eq_right h, ap_zero]
  · simp

private def piCoords (X : ι → C) [HasProduct X] :
    El (∏ᶜ X) →ₗ[R C] (∀ i, El (X i)) where
  toFun x i := ap (Pi.π X i) x
  map_add' x y := funext fun _ => map_add _ x y
  map_smul' a x := funext fun _ => map_smul _ a x

variable (X)

/-- Elements of a finite product via their coordinates. -/
def piTuple : (∀ i, El (X i)) ≃ₗ[R C] El (∏ᶜ X) :=
  (LinearEquiv.ofBijective (piCoords X) ⟨
    fun _ _ h => pi_ext fun i => congrFun h i,
    fun x => let ⟨y,h⟩ := pi_exists x; ⟨y,funext h⟩⟩).symm

lemma piTuple_symm_apply (x : El (∏ᶜ X)) :
    (piTuple X).symm x = fun i => ap (Pi.π X i) x := by rfl

@[simp] lemma ap_piTuple (x : ∀ i, El (X i)) (i : ι) :
    ap (Pi.π X i) (piTuple X x) = x i :=
  congrFun ((piTuple X).symm_apply_apply _) i

@[simp] lemma piTuple_eta (x : El (∏ᶜ X)) :
    piTuple X (fun i => ap (Pi.π X i) x) = x :=
  (piTuple X).apply_symm_apply _

variable {X}

lemma ap_pi_lift {Z : C} (f : ∀ i, Z ⟶ X i) (z : El Z) :
    ap (Pi.lift f) z = piTuple X (fun i => ap (f i) z) := by
  apply pi_ext; intro i; rw [← ap_comp, Pi.lift_comp_π, ap_piTuple]

lemma ap_pi_map {Y : ι → C} [HasProduct Y] (f : ∀ i, X i ⟶ Y i)
    (x : El (∏ᶜ X)) :
    ap (Limits.Pi.map f) x = piTuple Y (fun i => ap (f i) (ap (Pi.π X i) x)) := by
  apply pi_ext; intro i; rw [← ap_comp, Pi.map_π, ap_piTuple, ap_comp]

@[simp] lemma ap_pi_map_tuple {Y : ι → C} [HasProduct Y] (f : ∀ i, X i ⟶ Y i)
    (x : ∀ i, El (X i)) :
    ap (Limits.Pi.map f) (piTuple X x) = piTuple Y (fun i => ap (f i) (x i)) := by
  rw [ap_pi_map]; simp

omit [Finite ι] in
@[simp] lemma ap_pi_π_ι [DecidableEq ι] (i : ι) (x : El (X i)) :
    ap (Pi.π X i) (ap (Pi.ι X i) x) = x := by
  rw [← ap_comp, Pi.ι_π]; simp

omit [Finite ι] in
lemma ap_pi_π_ι_ne [DecidableEq ι] {i j : ι} (h : i ≠ j) (x : El (X i)) :
    ap (Pi.π X j) (ap (Pi.ι X i) x) = 0 := by
  rw [← ap_comp, Pi.ι_π, _root_.dite_eq_right h, ap_zero]

end BSD.SharedCat.FM

end OAI.NumberTheory.BirchSwinnertonDyer
