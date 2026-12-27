module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Category of formal series

Coefficient sequences, composed by convolution, in any preadditive category.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Vol

universe v u

/-- Same objects as the category `C`, morphisms formal power series in one variable. -/
structure Formal (C : Type*) where
  of ::
  base : C

namespace Formal

variable {C : Type u}

@[simp] lemma base_of (A : C) : (of A).base = A := rfl
@[simp] lemma of_base (X : Formal C) : of X.base = X := rfl

variable [Category.{v} C] [Preadditive C]

local instance : CategoryStruct (Formal C) where
  Hom X Y := ℕ → (X.base ⟶ Y.base)
  id X n := if n = 0 then 𝟙 X.base else 0
  comp f g n := ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2

lemma id_apply (X : Formal C) (n : ℕ) :
    (𝟙 X) n = if n = 0 then 𝟙 X.base else 0 := rfl

lemma comp_apply {X Y Z : Formal C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ g) n = ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2 := rfl

instance : Category (Formal C) where
  id_comp {X Y} f := by
    funext n
    rw [comp_apply, Finset.sum_eq_single_of_mem (0,n) (by simp)]
    · simp [id_apply]
    · rintro ⟨i,j⟩ hij h
      rw [Finset.mem_antidiagonal] at hij
      have : i ≠ 0 := by rintro rfl; simp_all
      simp [id_apply, this]
  comp_id {X Y} f := by
    funext n
    rw [comp_apply, Finset.sum_eq_single_of_mem (n,0) (by simp)]
    · simp [id_apply]
    · rintro ⟨i,j⟩ hij h
      rw [Finset.mem_antidiagonal] at hij
      have : j ≠ 0 := by rintro rfl; simp_all
      simp [id_apply, this]
  assoc f g h := by
    funext n
    simp only [comp_apply, Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_sigma']
    -- re-associate triples, as in MvPowerSeries.mul_assoc
    refine Finset.sum_nbij' (fun ⟨⟨_, j⟩, ⟨k, l⟩⟩ => ⟨(k, l+j), (l,j)⟩)
      (fun ⟨⟨i, _⟩, ⟨k, l⟩⟩ => ⟨(i+k, l), (i,k)⟩) ?_ ?_ ?_ ?_ ?_ <;>
      rintro ⟨⟨i,j⟩, ⟨k,l⟩⟩ <;> simp <;> omega

end Formal

abbrev Series {C : Type*} [Category C] [Preadditive C] (X Y : C) :=
  Formal.of X ⟶ Formal.of Y

namespace Formal

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y Z : Formal C}

local instance : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (ℕ → (X.base ⟶ Y.base)))

@[simp] lemma add_apply (f g : X ⟶ Y) (n : ℕ) : (f + g) n = f n + g n := rfl

instance : Preadditive (Formal C) where
  add_comp X Y Z f g h := by funext n; simp [comp_apply, Finset.sum_add_distrib]
  comp_add X Y Z f g h := by funext n; simp [comp_apply, Finset.sum_add_distrib]

@[ext] lemma ext {f g : X ⟶ Y} (h : ∀ n, f n = g n) : f = g := funext h

@[simp] lemma zero_apply (n : ℕ) : (0 : X ⟶ Y) n = 0 := rfl
@[simp] lemma neg_apply (f : X ⟶ Y) (n : ℕ) : (-f) n = - f n := rfl
@[simp] lemma sub_apply (f g : X ⟶ Y) (n : ℕ) : (f - g) n = f n - g n := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical induction s using Finset.induction_on <;> simp_all

variable {R : Type*} [Semiring R] [Linear R C]

local instance : Module R (X ⟶ Y) :=
  inferInstanceAs (Module R (ℕ → (X.base ⟶ Y.base)))

@[simp] lemma smul_apply (r : R) (f : X ⟶ Y) (n : ℕ) : (r • f) n = r • f n := rfl

instance : Linear R (Formal C) where
  smul_comp _ _ _ r f g := by ext; simp [comp_apply, Finset.smul_sum]
  comp_smul _ _ _ f r g := by ext; simp [comp_apply, Finset.smul_sum]

end Formal

namespace Formal

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : Formal C} {A B D : C}
variable {R : Type*} [Semiring R] [Linear R C]


/-- Evaluate at zero. -/
@[simps]
abbrev head (C : Type*) [Category C] [Preadditive C] : Formal C ⥤ C where
  obj := base
  map f := f 0
  map_id X := by simp [id_apply]
  map_comp f g := by simp [comp_apply]

instance : (head C).Additive where
  map_add := rfl

instance : (head C).Linear R where
  map_smul _ _ := rfl

/-- The constant series associated to a morphism. -/
def const (f : A ⟶ B) : Series A B := fun n => if n = 0 then f else 0

lemma const_apply (f : A ⟶ B) (n : ℕ) : const f n = if n = 0 then f else 0 := rfl
@[simp] lemma const_apply_zero (f : A ⟶ B) : const f 0 = f := rfl
@[simp] lemma const_apply_succ (f : A ⟶ B) (n : ℕ) : const f (n+1) = 0 := rfl
@[simp] lemma const_id (A : C) : const (𝟙 A) = 𝟙 (of A) := rfl
@[simp] lemma const_zero : const (0 : A ⟶ B) = 0 := by ext; simp [const_apply]

@[simp] lemma const_comp_apply (f : A ⟶ B) (g : of B ⟶ Y) (n : ℕ) :
    (const f ≫ g) n = f ≫ g n := by
  rw [comp_apply, Finset.sum_eq_single_of_mem (0,n) (by simp)]
  · simp
  · rintro ⟨i,j⟩ hij h
    rw [Finset.mem_antidiagonal] at hij
    have : i ≠ 0 := by rintro rfl; simp_all
    simp [const_apply, this]

@[simp] lemma comp_const_apply (f : X ⟶ of A) (g : A ⟶ B) (n : ℕ) :
    (f ≫ const g) n = f n ≫ g := by
  rw [comp_apply, Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · simp
  · rintro ⟨i,j⟩ hij h
    rw [Finset.mem_antidiagonal] at hij
    have : j ≠ 0 := by rintro rfl; simp_all
    simp [const_apply, this]

lemma const_comp (f : A ⟶ B) (g : B ⟶ D) :
    const (f ≫ g) = const f ≫ const g := by ext n; cases n <;> simp

@[simp] lemma const_add (f g : A ⟶ B) :
    const (f + g) = const f + const g := by ext n; cases n <;> simp

@[simp] lemma const_smul (r : R) (f : A ⟶ B) : const (r • f) = r • const f := by
  ext n; cases n <;> simp

/-- Embed constants. -/
@[simps]
abbrev embed (C : Type*) [Category C] [Preadditive C] : C ⥤ Formal C where
  obj := of
  map := const
  map_id := const_id
  map_comp := const_comp

instance : (embed C).Additive where
  map_add := const_add _ _

instance : (embed C).Linear R where
  map_smul _ _ := const_smul _ _

variable {E : Type*} [Category E] [Preadditive E]

/-- Extend an additive functor coefficientwise. -/
abbrev map (F : C ⥤ E) [F.Additive] : Formal C ⥤ Formal E where
  obj X := of (F.obj X.base)
  map f n := F.map (f n)
  map_id X := by ext n; simp [id_apply, apply_ite F.map]
  map_comp f g := by ext; simp [comp_apply]

@[simp] lemma map_obj_base (F : C ⥤ E) [F.Additive] (X : Formal C) :
    ((map F).obj X).base = F.obj X.base := rfl

@[simp] lemma map_map_apply (F : C ⥤ E) [F.Additive] (f : X ⟶ Y) (n : ℕ) :
    (map F).map f n = F.map (f n) := rfl

instance (F : C ⥤ E) [F.Additive] : (map F).Additive where
  map_add := by intros; ext; simp

instance [Linear R E] (F : C ⥤ E) [F.Additive] [F.Linear R] : (map F).Linear R where
  map_smul _ _ := by ext; simp

end Formal
end BSD.P3.Vol

end
end OAI.NumberTheory.BirchSwinnertonDyer
