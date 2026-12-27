module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic

/-!
# Elements of parts

The linear equivalence given by biproduct components on elements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.SharedCat.Parts

open FM

variable {C : Type*} [Category* C] {A B : C} {I : Type*} {X Y : I → C}

@[simps] def replaceBy [Preadditive C] (p : Parts X A) (e : ∀ i, X i ≅ Y i) :
    Parts Y A where
  ι i := (e i).inv ≫ p.ι i
  π i := p.π i ≫ (e i).hom
  ι_π _ := by simp
  ι_π_ne h := by simp [p.ι_π_ne_assoc h]
  sum_id := ⟨p.support, by simpa using p.total_support⟩

variable [Abelian C] (p : Parts X A)

/-- Coordinates of an element. -/
def coord : El A ≃ₗ[R C] (∀ i, El (X i)) where
  toFun a i := ap (p.π i) a
  invFun x := ∑ i ∈ p.support, ap (p.ι i) (x i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _
  left_inv a := by simpa using ap_congr p.total_support a
  right_inv x := by
    ext i
    by_cases hi : i ∈ p.support
    · dsimp
      rw [map_sum, Finset.sum_eq_single_of_mem i hi, ← ap_comp]
      · simp
      · intro j _ h
        rw [← ap_comp,p.ι_π_ne h,ap_zero]
    · have := (FM.isZero_iff _).mp (p.isZero hi)
      exact (this _).trans (this _).symm

lemma coord_apply (x : El A) (i) : p.coord x i = ap (p.π i) x := rfl

lemma coord_symm_apply (x) :
    p.coord.symm x = ∑ i ∈ p.support, ap (p.ι i) (x i) := rfl

lemma coord_ext {x y : El A} (h : ∀ i, ap (p.π i) x = ap (p.π i) y) :
    x = y :=
  p.coord.injective (funext h)

@[simp] lemma ap_π_symm (i x) : ap (p.π i) (p.coord.symm x) = x i :=
  congrFun (p.coord.apply_symm_apply x) i

lemma ap_desc_symm (f : ∀ i, X i ⟶ B) (x) :
    ap (p.desc f) (p.coord.symm x) = ∑ i ∈ p.support, ap (f i) (x i) := by
  simp [desc]

lemma ap_lift (f : ∀ i, B ⟶ X i) (x) :
    ap (p.lift f) x = p.coord.symm fun i => ap (f i) x := by
  exact p.coord_ext fun _ => by rw [← ap_comp]; simp

lemma ap_diag_symm (q : Parts Y B) (f : ∀ i, X i ⟶ Y i) (x) :
    ap (p.diag q f) (p.coord.symm x) =
      q.coord.symm fun i => ap (f i) (x i) := by
  exact q.coord_ext fun _ => by rw [← ap_comp,p.diag_π]; simp

end BSD.SharedCat.Parts

end OAI.NumberTheory.BirchSwinnertonDyer
