module
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Concrete nonnegative complexes indexed by ℤ
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Nonneg
open scoped ZeroObject
open CategoryTheory Limits

universe u v
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
noncomputable section

abbrev obj (X : ℕ → C) : ℤ → C
  | .ofNat n => X n
  | .negSucc _ => 0


def diff {X : ℕ → C} (d : ∀ n, X n ⟶ X (n + 1)) : ∀ i, obj X i ⟶ obj X (i + 1)
  | .ofNat n => d n
  | .negSucc _ => 0

lemma sq {X : ℕ → C} (d : ∀ n, X n ⟶ X (n + 1))
    (h : ∀ n, d n ≫ d (n + 1) = 0) (i : ℤ) : diff d i ≫ diff d (i + 1) = 0 := by
  cases i with
  | ofNat n => exact h n
  | negSucc n => rw [diff, zero_comp]

abbrev complex (X : ℕ → C) (d : ∀ n, X n ⟶ X (n + 1))
    (h : ∀ n, d n ≫ d (n + 1) = 0) : CochainComplex C ℤ :=
  .of (obj X) (diff d) (sq d h)

lemma d {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1))
    (h : ∀ n, f n ≫ f (n + 1) = 0) (n : ℕ) :
    (complex X f h).d n ↑(n+1) = f n := by
  exact CochainComplex.of_d (obj X) (diff f) n

lemma isZero_neg {X : ℕ → C} {d : ∀ n, X n ⟶ X (n + 1)}
    {h : ∀ n, d n ≫ d (n + 1) = 0} {i : ℤ} (hi : i < 0) :
    IsZero ((complex X d h).X i) := by
  cases i with
  | ofNat _ => simp at hi; omega
  | negSucc _ => exact isZero_zero C

section
variable {A B : CochainComplex C ℤ}
variable (hA : ∀ {i : ℤ}, i < 0 → IsZero (A.X i))

omit [HasZeroObject C] in
include hA in
lemma hom_ext {f g : A ⟶ B} (h : ∀ n : ℕ, f.f n = g.f n) : f = g := by
  ext i
  cases i with
  | ofNat n => exact h n
  | negSucc n => exact (hA (by omega)).eq_of_src ..

omit [HasZeroObject C] in
include hA in
lemma mk_comm (f : ∀ i, A.X i ⟶ B.X i)
    (comm : ∀ n : ℕ, f n ≫ B.d n ↑(n+1) = A.d n ↑(n+1) ≫ f ↑(n+1)) (i : ℤ) :
    f i ≫ B.d i (i + 1) = A.d i (i + 1) ≫ f (i + 1) := by
  cases i with
  | ofNat n => exact comm n
  | negSucc n => exact (hA (by omega)).eq_of_src ..

def mkHom (f : ∀ n : ℕ, A.X n ⟶ B.X n)
    (comm : ∀ n, f n ≫ B.d n ↑(n+1) = A.d n ↑(n+1) ≫ f (n+1)) : A ⟶ B :=
  CochainComplex.ofHom (fun
    | .ofNat n => f n
    | .negSucc _ => 0) (mk_comm hA _ comm)

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Nonneg
