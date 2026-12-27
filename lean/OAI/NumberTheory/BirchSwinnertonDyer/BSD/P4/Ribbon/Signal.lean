module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape

/-!
# Matrix profiles of star operations

The profile (`Signal`) is a matrix in Betti-lattice coordinates. More precisely
in the PMat sensor test over ℓ at a tuple `g` of Galois elements, if M denotes
the operation matrix in ordinary coordinates, then the profile matrix is

  action of Y on (g yRoot)⁻¹ • M • action of X on (g xRoot).

This file merely defines the types and notations.
Normalization makes coefficient morphisms have constant integral profile,
and plain switch have identity profile.

* `Msg X Y`: integral matrix
* `Signal X Y`: function (ℓ,g) ↦ matrix
* `signal X Y f`: profile from integral matrix
* `identity X Y`: identity integral matrix (when shapes agree)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2

abbrev Msg (X Y : Ribbon) := Matrix Y.coeff.ι X.coeff.ι ℤ

/-- Profile matrix, in Betti-lattice coordinates. -/
abbrev Signal (X Y : Ribbon) :=
  ∀ ℓ : Nat.Primes, (ℝ → GQ) → Matrix Y.coeff.ι X.coeff.ι ℤ_[ℓ]

variable {X Y Z : Ribbon}

/-- Profile from an integral matrix. -/
def signal (X Y : Ribbon) (m : Msg X Y) : Signal X Y :=
  fun ℓ _ => m.castInt ℤ_[ℓ]

@[simp] lemma signal_apply (X Y m ℓ g) : signal X Y m ℓ g = m.castInt ℤ_[ℓ] := rfl

@[simp] lemma signal_zero (X Y) : signal X Y 0 = 0 :=
  funext fun _ => funext fun _ => Matrix.castInt_zero _

@[simp] lemma signal_add (X Y m n) : signal X Y (m+n) = signal X Y m + signal X Y n :=
  funext fun _ => funext fun _ => Matrix.castInt_add _ _ _

@[simp] lemma signal_neg (X Y m) : signal X Y (-m) = -signal X Y m :=
  funext fun _ => funext fun _ => Matrix.castInt_neg _ _

@[simp] lemma signal_sub (X Y m n) : signal X Y (m-n) = signal X Y m - signal X Y n :=
  funext fun _ => funext fun _ => Matrix.castInt_sub _ _ _

@[simp] lemma signal_sum {ι : Type*} (X Y) (s : Finset ι) (f : ι → Msg X Y) :
    signal X Y (∑ i ∈ s, f i) = ∑ i ∈ s, signal X Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => simp [hi,ih]

lemma signal_mul (X Y Z) (m : Msg X Y) (n : Msg Y Z) :
    signal X Z (n * m) = fun ℓ g => signal Y Z n ℓ g * signal X Y m ℓ g :=
  funext fun _ => funext fun _ => Matrix.castInt_mul _ _ _

section

/-- Identity matrix for matching shapes, zero otherwise. -/
def align (a b : Shape) : Matrix b a ℤ :=
  if e : a = b then by subst b; exact 1 else 0

variable {a b c d : Shape}

@[simp] lemma align_self (a : Shape) : align a a = 1 := by simp [align]

lemma align_mul (h₁ : a = b) (h₂ : b = c) :
    align b c * align a b = align a c := by
  subst_vars; simp

lemma align_square {m : Matrix c a ℤ} {n : Matrix d b ℤ}
    (h₁ : a = b) (h₂ : c = d) (h : HEq m n) :
    n * align a b = align c d * m := by
  subst_vars
  simp

lemma align_left {m : Matrix c a ℤ} {n : Matrix d a ℤ}
    (h₂ : c = d) (h : HEq m n) : align c d * m = n := by
  subst_vars; simp

lemma align_right {m : Matrix c b ℤ} {n : Matrix c a ℤ}
    (h₁ : a = b) (h : HEq m n) : m * align a b = n := by
  subst_vars; simp

end

/-- Identity matrix if shapes match. -/
abbrev identity (X Y : Ribbon) : Msg X Y :=
  align _ _

@[simp] lemma identity_self (X) : identity X X = 1 := align_self _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
