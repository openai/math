module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Grade
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel

/-!
# Contraction by a vector field
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A : Type} [CommRing R] [CommRing A] (f : R →+* A)

structure VectorField where
  v : A →+ A
  prod : ∀ a b, v (a*b) = a * v b + b * v a
  const : ∀ r, v (f r) = 0

namespace VectorField

variable {f} (V : VectorField f)

def onSym (a : A) : List A → Forms f
  | [] => 0
  | x::r => V.v x • sym f a r - D f x * onSym a r

lemma onSym_mul (a b : A) (r : List A) : V.onSym (a*b) r = a • V.onSym b r := by
  induction r with
  | nil => simp [onSym]
  | cons x r ih =>
    rw [onSym, onSym, ih, smul_sub, ← smul_sym, mul_smul_comm,
      smul_comm a (V.v x)]

lemma good_onSym : Good f V.onSym := by
  constructor
  · intro a b r
    induction r with
    | nil => simp [onSym]
    | cons x r ih =>
      rw [onSym, onSym, onSym, ih, mul_add, (good f).add, smul_add]; abel
  · intro a l x y r
    induction l with
    | nil =>
      simp only [List.nil_append, onSym, map_add, add_smul, add_mul]
      abel
    | cons z l ih =>
      simp only [List.cons_append, onSym]
      rw [ih, mul_add, (good f).sum, smul_add]; abel
  · intro a l x y r
    induction l with
    | nil =>
      rw [mul_comm a x, mul_comm a y, onSym_mul, onSym_mul]
      simp only [List.nil_append, onSym, V.prod, D_mul, add_smul,
        add_mul, smul_sub, smul_mul_assoc, mul_smul]
      abel
    | cons z l ih =>
      simp only [List.cons_append, onSym]
      rw [ih, mul_add, (good f).prod, smul_add]; abel
  · intro a l b r
    induction l with
    | nil => simp [onSym, V.const, D_const]
    | cons z l ih =>
      rw [List.cons_append, onSym, ih, (good f).const, smul_zero, mul_zero, sub_self]
  · intro a l x r
    induction l with
    | nil =>
      rw [List.nil_append, onSym, onSym, mul_sub, ← mul_assoc,
        D_sq, zero_mul, sub_zero, mul_smul_comm, D_sym, sub_self]
    | cons z l ih =>
      rw [List.cons_append, onSym, ih, (good f).alt, smul_zero, mul_zero, sub_self]

def contract : Forms f →ₗ[A] Forms f where
  __ := lift f _ V.good_onSym
  map_smul' a x := by
    change lift f _ V.good_onSym (a • x) = a • lift f _ V.good_onSym x
    induction x using induction with
    | sym => rw [smul_sym, lift_sym, lift_sym, onSym_mul]
    | add _ _ ih jh => rw [smul_add, map_add, ih, jh, map_add, smul_add]

lemma contract_sym (a : A) (l : List A) : V.contract (sym f a l) = V.onSym a l :=
  lift_sym f _ V.good_onSym ..

lemma contract_C (a : A) : V.contract (C f a) = 0 := by
  rw [← sym_nil, contract_sym, onSym]

lemma contract_D_mul (a : A) (x : Forms f) :
    V.contract (D f a * x) = V.v a • x - D f a * V.contract x := by
  induction x using induction with
  | sym => rw [D_sym, contract_sym, contract_sym, onSym]
  | add _ _ ih jh =>
    rw [mul_add, map_add, ih, jh, map_add, mul_add, smul_add]; abel

lemma contract_D (a : A) : V.contract (D f a) = C f (V.v a) := by
  rw [← mul_one (D f a), contract_D_mul, ← C_mul]
  simp [show V.contract 1 = 0 from V.contract_C 1]

lemma contract_mem {n : ℕ} {x : Forms f} (hx : x ∈ grade f n) :
    V.contract x ∈ grade f (n-1) := by
  induction x, hx using grade_induction with
  | add _ _ _ _ ih jh => rw [map_add]; exact (grade f _).add_mem ih jh
  | sym a l h =>
    subst n
    induction l with
    | nil =>
      rw [sym_nil, contract_C]; exact (grade f _).zero_mem
    | cons x l ih =>
      rw [← D_sym, contract_D_mul, List.length_cons, Nat.add_sub_cancel]
      apply (grade f _).sub_mem
      · exact (grade f _).smul_mem _ (sym_mem _ _ _ rfl)
      · cases l with
        | nil => rw [sym_nil, contract_C, mul_zero]; exact (grade f _).zero_mem
        | cons y l =>
          simpa [Nat.add_comm] using mul_mem_grade (D_mem _ _) ih

end VectorField
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
