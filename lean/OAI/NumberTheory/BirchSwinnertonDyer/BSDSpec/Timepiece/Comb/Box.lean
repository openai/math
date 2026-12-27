module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.LM.Tools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy

/-!
Restriction to a finite box, and its rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] {X : C}
variable {A : Type*} [Ring A]

def LM.box (M : LM I A) (S T : Finset (Cell I)) : Matrix S T A :=
  Matrix.of (fun i j => M.entry i j)

@[simp] lemma LM.box_apply (M : LM I A) (S T) (i j) :
    M.box S T i j = M.entry i j := rfl

def LM.boxRank [Length C] (M : LM I (End X)) (S T : Finset (Cell I)) : ℝ :=
  matrixRank len (M.box S T)

/-- Action of a finite matrix on columns. -/
def matrixAct [Fintype J] (M : Matrix I J (End X)) :
    (J → El X) →ₗ[R C] (I → El X) where
  toFun x i := ∑ j, ap (End.coeHom (M i j)) (x j)
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' r x := by ext; simp [Finset.smul_sum]

lemma matrixAct_apply [Fintype J] (M : Matrix I J (End X)) (x i) :
    matrixAct M x i = ∑ j, ap (End.coeHom (M i j)) (x j) := rfl

namespace Series
variable (S : Finset (Cell I))

def read : Series I X →ₗ[R C] (S → El X) :=
  LinearMap.pi (fun i => eval i)

@[simp] lemma read_apply (x : Series I X) (i) : read S x i = x i := rfl

def write : (S → El X) →ₗ[R C] Series I X :=
  ∑ i : S, (single i).comp (LinearMap.proj i)


lemma write_eq (x : S → El X) : write S x = ∑ i : S, single i (x i) := by
  simp [write, LinearMap.sum_apply]

lemma write_apply (x : S → El X) (i) :
    write S x i = if h : i ∈ S then x ⟨i, h⟩ else 0 := by
  rw [write_eq, sum_apply]
  by_cases h : i ∈ S
  · rw [_root_.dite_eq_left h, Finset.sum_eq_single (⟨i, h⟩ : S)]
    · simp
    · intro j _ hj
      exact single_of_ne (fun e => hj (Subtype.ext e.symm)) _
    · simp
  · rw [_root_.dite_eq_right h]
    refine Finset.sum_eq_zero (fun j _ => single_of_ne ?_ _)
    rintro rfl
    exact h j.prop

@[simp] lemma write_val (x : S → El X) (i : S) : write S x i = x i := by
  simp [write_apply]

@[simp] lemma read_write (x : S → El X) : read S (write S x) = x := by ext; simp

lemma read_surjective : Surjective (read (X := X) S) :=
  fun x => ⟨_, read_write S x⟩

lemma write_injective : Injective (write (X := X) S) :=
  LeftInverse.injective (read_write S)

lemma write_read (x : Series I X) : write S (read S x) = (LM.crop S).act x := by
  ext i
  by_cases h : i ∈ S <;> simp [write_apply, h]

lemma act_crop_write (x : S → El X) : (LM.crop S).act (write S x) = write S x := by
  rw [← write_read, read_write]

end Series


namespace LM
open Series

lemma box_apply_act (M : LM I (End X)) (S T : Finset (Cell I)) (x) :
    matrixAct (M.box S T) x = read S (M.act (write T x)) := by
  ext i
  simp [matrixAct_apply, write_eq]

lemma act_crop_box (M : LM I (End X)) (S T : Finset (Cell I)) (x) :
    (crop S * M * crop T).act x = write S (matrixAct (M.box S T) (read T x)) := by
  rw [box_apply_act, write_read, write_read, act_mul, act_mul]

end LM

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
