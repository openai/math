module

public import OAI.NumberTheory.BirchSwinnertonDyer.Ops

/-!
# Iterated positive Tate twist

This keeps the shape definitionally. Iteration at successor is
definitionally `.twist` (and iteration at zero is identity).
Used for the positive samples.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Common
def shiftOp {X : Type*} (f : X → X) (x : X) (n : ℕ) : X :=
  Nat.rec x (fun _ => f) n

lemma shiftOp_smul {R X : Type*} [Monoid R] [MulAction R X]
    (a : R) (x : X) (n : ℕ) :
    shiftOp (a • ·) x n = a^n • x := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih => rw [pow_succ', mul_smul, ← ih]; rfl

variable (A : Coeff)

/-- Iterated Tate twist. -/
@[instance_reducible] def shift (n : ℕ) : Coeff where
  ι := A.ι
  conj := shiftOp (- ·) A.conj n
  act ℓ :=
    { toFun := fun g => shiftOp ((cycChar.val ℓ g) • ·) (A.act ℓ g) n
      map_one' := by rw [shiftOp_smul, map_one, map_one, one_pow, one_smul]
      map_mul' := by
        intros
        rw [shiftOp_smul, shiftOp_smul, shiftOp_smul,
          map_mul, map_mul, mul_pow, mul_smul, Matrix.smul_mul, Matrix.mul_smul] }
  continuous_act ℓ := by
    change Continuous (fun g => shiftOp _ _ n)
    simp_rw [shiftOp_smul]
    exact ((cycChar.val ℓ).continuous.pow _).smul (A.continuous_act ℓ)
  act_conj ℓ := by
    change shiftOp ((cycChar.val ℓ qbarConj) • ·) (A.act ℓ qbarConj) n = _
    rw [cycChar.odd, A.act_conj]
    induction n with
    | zero => rfl
    | succ n ih =>
      change (-1 : ℤ_[ℓ]) • shiftOp _ _ n = (-(shiftOp (- ·) A.conj n)).castInt _
      rw [neg_one_smul, Matrix.castInt_neg, ih]

lemma shift_zero : A.shift 0 = A := rfl
lemma shift_succ (n : ℕ) : A.shift (n+1) = (A.shift n).twist := rfl

lemma shift_act (n : ℕ) (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    (A.shift n).act ℓ g = (cyc ℚ ℓ g).val ^ n • A.act ℓ g :=
  shiftOp_smul ..

lemma shift_conj (n : ℕ) :
    (A.shift n).conj = (-1 : ℤ)^n • A.conj := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    change -(A.shift n).conj = _
    rw [ih, pow_succ', mul_smul, neg_one_smul]

lemma shift_add (i j : ℕ) : A.shift (i+j) = (A.shift i).shift j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg twist ih

variable {A} {B : Coeff}

lemma IsEquivariant.shift {f : Matrix B.ι A.ι ℤ} (h : A.IsEquivariant B f) (n : ℕ) :
    (A.shift n).IsEquivariant (B.shift n) f := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.twist

/-- Twisting arrows along with objects. -/
@[simps] def Hom.shift (f : A ⟶ B) (n : ℕ) : A.shift n ⟶ B.shift n :=
  ⟨_, f.isEquivariant.shift n⟩

/-- Shift as a functor. -/
@[instance_reducible] def shiftFunctor (n : ℕ) : Coeff ⥤ Coeff where
  obj A := A.shift n
  map f := f.shift n
  map_id _ := rfl
  map_comp _ _ := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
