module

public import Mathlib.Data.Matrix.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

/-!
Bridges for transferring ring identities between models and operators. The
main application is transferring Wind identities from cuffed letters on
live samples, to operators via echoes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

/-- A subring of the product, unpacked. -/
structure Bridge (A B : Type) [Ring A] [Ring B] where
  rel : A → B → Prop
  zero : rel 0 0
  one : rel 1 1
  add : ∀ {a a' b b'}, rel a b → rel a' b' → rel (a+a') (b+b')
  mul : ∀ {a a' b b'}, rel a b → rel a' b' → rel (a*a') (b*b')
  neg : ∀ {a b}, rel a b → rel (-a) (-b)

variable {A B : Type} [Ring A] [Ring B]

namespace Bridge

variable (r : Bridge A B) {a a' : A} {b b' : B}

lemma sub (h : r.rel a b) (k : r.rel a' b') : r.rel (a-a') (b-b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact r.add h (r.neg k)

lemma pow (h : r.rel a b) (n : ℕ) : r.rel (a^n) (b^n) := by
  induction n with
  | zero => simpa using r.one
  | succ n ih => rw [pow_succ, pow_succ]; exact r.mul ih h

lemma sum {ι : Type} (s : Finset ι) {f : ι → A} {g : ι → B} (h : ∀ i, r.rel (f i) (g i)) :
    r.rel (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using r.zero
  | insert _ _ hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs]; exact r.add (h _) ih

def matrix (J : Type) [Fintype J] [DecidableEq J] :
    Bridge (Matrix J J A) (Matrix J J B) where
  rel x y := ∀ i j, r.rel (x i j) (y i j)
  zero _ _ := r.zero
  one i j := by
    rw [Matrix.one_apply, Matrix.one_apply]
    split
    · exact r.one
    · exact r.zero
  add h k _ _ := r.add (h ..) (k ..)
  mul h k _ _ := r.sum _ fun _ => r.mul (h ..) (k ..)
  neg h _ _ := r.neg (h ..)

def graph (f : A →+* B) : Bridge A B where
  rel x y := f x = y
  zero := f.map_zero
  one := f.map_one
  add h k := (f.map_add ..).trans (congrArg₂ _ h k)
  mul h k := (f.map_mul ..).trans (congrArg₂ _ h k)
  neg h := (f.map_neg ..).trans (congrArg _ h)

variable {R : Type} [Ring R] {X : DC R}

/-- Model additive signal. -/
def sonar (ρ : B →+* DC.End X) (σ : A →+ X) : Bridge A B where
  rel a b := ∀ t, (ρ b).f (σ t) = σ (a*t)
  zero t := by rw [map_zero, zero_mul, map_zero]; rfl
  one t := by rw [map_one, one_mul]; rfl
  add h k t := by rw [map_add, add_mul, map_add, ← h, ← k]; rfl
  mul h k t := by rw [map_mul, mul_assoc, ← h, ← k]; rfl
  neg h t := by rw [map_neg, neg_mul, map_neg, ← h]; rfl

end Bridge

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
