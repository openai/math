module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Basic

/-!
# Cube vertices and axes

Inserting a fixed coordinate with `pin` identifies a grid of dimension n with
a face of a grid of dimension n + 1.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint


@[ext] structure Grid (A : Type) (n : ℕ) where
  c : Fin n → A

variable {A : Type} {n m k : ℕ}
instance [Finite A] : Finite (Grid A n) := Finite.of_injective Grid.c (fun _ _ => Grid.ext)
instance [Preorder A] : Preorder (Grid A n) := .lift Grid.c
instance : Unique (Grid A 0) where
  default := ⟨Fin.elim0⟩
  uniq _ := Grid.ext (Subsingleton.elim _ _)

instance [Zero A] : Zero (Grid A n) := ⟨⟨fun _ => 0⟩⟩
instance [One A] : One (Grid A n) := ⟨⟨fun _ => 1⟩⟩
@[simp] theorem Grid.zero_c [Zero A] (i : Fin n) : (0 : Grid A n).c i = 0 := rfl
@[simp] theorem Grid.one_c [One A] (i : Fin n) : (1 : Grid A n).c i = 1 := rfl

inductive Bit | lo | hi deriving DecidableEq
instance : Zero Bit := ⟨.lo⟩
instance : One Bit := ⟨.hi⟩
instance : Preorder Bit := .lift (fun _ => (0:ℕ))
instance : Finite Bit :=
  Finite.of_surjective (Bool.rec (motive := fun _ => Bit) 0 1)
    (by rintro (_|_); exact ⟨false,rfl⟩; exact ⟨true,rfl⟩)

/-- Chaotic cube category. -/
abbrev Wire := Grid Bit

def hop (x y : Wire n) : x ⟶ y := homOfLE (fun _ => Nat.le_refl 0)

instance {x y : Wire n} (f : x ⟶ y) : IsIso f := ⟨hop y x, rfl, rfl⟩

variable [Preorder A]

theorem gridExt {C : Type*} [Category* C] {F G : C ⥤ Grid A n}
    (h : ∀ x i, (F.obj x).c i = (G.obj x).c i) : F = G :=
  CategoryTheory.Functor.ext (fun x => Grid.ext (funext (h x))) fun _ _ _ => rfl

/-- Face insertion. -/
def pin (i : Fin (n+1)) (a : A) : Grid A n ⥤ Grid A (n+1) :=
  Monotone.functor (f := fun x => ⟨i.insertNth (α := fun _ => A) a x.c⟩) (by
    intro x y h
    change i.insertNth (α := fun _ => A) a x.c ≤ i.insertNth (α := fun _ => A) a y.c
    intro j; cases j using i.succAboveCases
    · simp
    · rename_i j; simpa using h j)

@[simp] theorem pin_here (i : Fin (n+1)) (a : A) (x : Grid A n) :
    ((pin i a).obj x).c i = a := i.insertNth_apply_same (α := fun _ => A) a x.c

@[simp] theorem pin_there (i : Fin (n+1)) (a : A) (x : Grid A n) (j) :
    ((pin i a).obj x).c (i.succAbove j) = x.c j := i.insertNth_apply_succAbove (α := fun _ => A) a x.c j

theorem pin_swap (i : Fin (n+2)) (j : Fin (n+1)) (a b : A) :
    pin j b ⋙ pin i a =
    pin (j.predAbove i) a ⋙ pin (i.succAbove j) b := by
  apply gridExt; intro x k
  simp only [Functor.comp_obj]
  cases k using i.succAboveCases
  · rw [pin_here]
    conv_rhs => rhs; rw [← Fin.succAbove_succAbove_predAbove i j]
    simp
  · rename_i k; cases k using j.succAboveCases
    · simp
    · rw [pin_there, pin_there, ← Fin.succAbove_succAbove_succAbove_predAbove,
        pin_there, pin_there]

/-- Concatenation witness keeps all usual Nat addition casts out of product formulas. -/
structure Split (m n k : ℕ) : Prop where
  eqn : m+n=k

namespace Split

theorem std (m n) : Split m n (m+n) := ⟨rfl⟩

def l (s : Split m n k) (i : Fin m) : Fin k := ⟨i, by have := s.eqn; omega⟩
def r (s : Split m n k) (i : Fin n) : Fin k := ⟨m+i, by have := s.eqn; omega⟩

@[simp] theorem l_val (s : Split m n k) (i) : (s.l i).val = i.val := rfl
@[simp] theorem r_val (s : Split m n k) (i) : (s.r i).val = m+i.val := rfl

theorem sum {E : Type*} [AddCommMonoid E] (s : Split m n k) (f : Fin k → E) :
    ∑ i, f i = ∑ i, f (s.l i) + ∑ j, f (s.r j) := by
  rcases s with ⟨rfl⟩
  exact Fin.sum_univ_add f

theorem either (s : Split m n k) (i : Fin k) : (∃ j, s.l j = i) ∨ ∃ j, s.r j = i := by
  rcases s with ⟨rfl⟩
  cases i using Fin.addCases with
  | left i => exact .inl ⟨i,rfl⟩
  | right i => exact .inr ⟨i,rfl⟩

theorem downL (s : Split (m+1) n (k+1)) : Split m n k := ⟨by have := s.eqn; omega⟩
theorem downR (s : Split m (n+1) (k+1)) : Split m n k := ⟨by have := s.eqn; omega⟩

theorem ll (s : Split (m+1) n (k+1)) (i j) :
    (s.l i).succAbove (s.downL.l j) = s.l (i.succAbove j) := by
  ext; simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]

theorem lr (s : Split (m+1) n (k+1)) (i j) :
    (s.l i).succAbove (s.downL.r j) = s.r j := by
  ext; simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]
  split <;> omega

theorem rl (s : Split m (n+1) (k+1)) (i j) :
    (s.r i).succAbove (s.downR.l j) = s.l j := by
  ext; simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]
  omega

theorem rr (s : Split m (n+1) (k+1)) (i j) :
    (s.r i).succAbove (s.downR.r j) = s.r (i.succAbove j) := by
  ext; simp [Fin.succAbove, Fin.lt_def, apply_ite Fin.val]
  split <;> omega

end Split

def project (f : Fin m → Fin n) : Grid A n ⥤ Grid A m :=
  Monotone.functor (f := fun x => ⟨x.c ∘ f⟩) (fun _ _ h i => h (f i))

@[simp] theorem project_c (f : Fin m → Fin n) (x : Grid A n) (i) :
    ((project f).obj x).c i = x.c (f i) := rfl

theorem Split.pin_ll (s : Split (m+1) n (k+1)) (i) (a : A) :
    pin (s.l i) a ⋙ project s.l = project s.downL.l ⋙ pin i a := by
  apply gridExt; intro x j
  cases j using i.succAboveCases <;> simp [← s.ll]

theorem Split.pin_lr (s : Split (m+1) n (k+1)) (i) (a : A) :
    pin (s.l i) a ⋙ project s.r = project s.downL.r := by
  apply gridExt; intro x j; simp [← s.lr i]

theorem Split.pin_rl (s : Split m (n+1) (k+1)) (i) (a : A) :
    pin (s.r i) a ⋙ project s.l = project s.downR.l := by
  apply gridExt; intro x j; simp [← s.rl i]

theorem Split.pin_rr (s : Split m (n+1) (k+1)) (i) (a : A) :
    pin (s.r i) a ⋙ project s.r = project s.downR.r ⋙ pin i a := by
  apply gridExt; intro x j
  cases j using i.succAboveCases <;> simp [← s.rr]

/-! ### Signs -/

def sgn (n : ℕ) : ℚ := (-1)^n
@[simp] theorem sgn_zero : sgn 0 = 1 := pow_zero _
theorem sgn_add (n m) : sgn (n+m) = sgn n * sgn m := pow_add ..
@[simp] theorem sgn_succ (n) : sgn (n+1) = -sgn n := by simp [sgn, pow_succ]

@[simp] theorem sgn_mul_self (n) : sgn n * sgn n = 1 := by simp [sgn, ← mul_pow]

theorem sgn_swap (i : Fin (n+1)) (j : Fin n) :
    sgn (i.succAbove j).val * sgn (j.predAbove i).val = -(sgn i * sgn j) := by
  obtain hi | hi := lt_or_ge j.castSucc i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hi, Fin.val_castSucc]
    have : (j.predAbove i).val + 1 = i.val := by
      rw [Fin.predAbove_of_castSucc_lt _ _ hi, Fin.val_pred]
      omega
    rw [← this, sgn_succ]; simp [mul_comm]
  · rw [Fin.succAbove_of_le_castSucc _ _ hi, Fin.predAbove_of_le_castSucc _ _ hi]
    simp [mul_comm]

theorem cancel {E : Type*} [AddCommGroup E] [Module ℚ E] (f : Fin (n+1) → Fin n → E)
    (swap : ∀ i j, f i j = f (i.succAbove j) (j.predAbove i)) :
    ∑ i, ∑ j, sgn i.val • sgn j.val • f i j = 0 := by
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_ninvolution
    (fun p => (p.1.succAbove p.2, p.2.predAbove p.1))
  · rintro ⟨i,j⟩; dsimp
    rw [swap i j, smul_smul, smul_smul, sgn_swap, neg_smul, add_neg_cancel]
  · exact fun _ _ he => Fin.succAbove_ne _ _ (congrArg Prod.fst he)
  · exact fun _ => Finset.mem_univ _
  · intro p; simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

end BSD.P6.PathMark.Paint
end
end OAI.NumberTheory.BirchSwinnertonDyer
