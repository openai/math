module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Names
public import OAI.NumberTheory.Langlands.Ac
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Array shapes and rational matrix additive category

Work with `a : Mat` (`Mat : Ac`) and coordinates `Idx a`.
Basic shapes: `0`, `bip a b`, `Mat.one`, `Mat.prod a b`, `Mat.keys K`.
Coordinate types on these are definitionally `Empty`, `Sum`, `Unit`, `Prod`, `↥K`.
See `Mat.get`, `Mat.of` for morphism coordinates (column-vector convention).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
open scoped Ac

namespace MatAux

/-- Small codes for finite array shapes. Internal; use `(a : Mat)`. -/
inductive Outline : Type
  | o | u
  | s (a b : Outline)
  | p (a b : Outline)
  | k (K : Finset Key)

def idx : Outline → Type :=
  Outline.rec Empty Unit (fun _ _ => Sum) (fun _ _ => Prod) (fun K => ↥K)

instance idxFinite : ∀ a, Fintype (idx a) :=
  Outline.rec (inferInstanceAs (Fintype Empty)) (inferInstanceAs (Fintype Unit))
    (fun a b _ _ => inferInstanceAs (Fintype (idx a ⊕ idx b)))
    (fun a b _ _ => inferInstanceAs (Fintype (idx a × idx b)))
    (fun K => inferInstanceAs (Fintype ↥K))

open scoped Classical

variable (A B : Type)
def fstM : Matrix A (A ⊕ B) ℚ := .fromCols 1 0
def sndM : Matrix B (A ⊕ B) ℚ := .fromCols 0 1
def inlM : Matrix (A ⊕ B) A ℚ := .fromRows 1 0
def inrM : Matrix (A ⊕ B) B ℚ := .fromRows 0 1

def idM : Matrix A A ℚ := 1

variable [Fintype A] [Fintype B]
theorem inl_fst : fstM A B * inlM A B = 1 := by
  simp [fstM, inlM, Matrix.fromCols_mul_fromRows]
theorem inl_snd : sndM A B * inlM A B = 0 := by
  simp [sndM, inlM, Matrix.fromCols_mul_fromRows]
theorem inr_fst : fstM A B * inrM A B = 0 := by
  simp [fstM, inrM, Matrix.fromCols_mul_fromRows]
theorem inr_snd : sndM A B * inrM A B = 1 := by
  simp [sndM, inrM, Matrix.fromCols_mul_fromRows]
theorem total : inlM A B * fstM A B + inrM A B * sndM A B = idM (A ⊕ B) := by
  simp only [inlM, inrM, fstM, sndM, Matrix.fromRows_mul_fromCols]
  ext (i|i) (j|j) <;> simp [idM, Matrix.one_apply]

end MatAux

open MatAux
open scoped Classical

/-- Rational matrices acting on arrays. -/
def Mat : Ac where
  Carrier := Outline
  Hom a b := Matrix (idx b) (idx a) ℚ
  id _ := 1
  seq f g := g * f
  id_seq := Matrix.mul_one
  seq_id := Matrix.one_mul
  seq_assoc _ _ _ := (Matrix.mul_assoc ..).symm
  add_seq _ _ _ := Matrix.mul_add ..
  seq_add _ _ _ := Matrix.add_mul ..
  zero := .o
  id_zero := by
    ext i
    exact Empty.elim i
  plus := .s
  fst {a b} := fstM (idx a) (idx b)
  snd {a b} := sndM (idx a) (idx b)
  inl {a b} := inlM (idx a) (idx b)
  inr {a b} := inrM (idx a) (idx b)
  inl_fst a b := inl_fst (idx a) (idx b)
  inl_snd a b := inl_snd (idx a) (idx b)
  inr_fst a b := inr_fst (idx a) (idx b)
  inr_snd a b := inr_snd (idx a) (idx b)
  total a b := total (idx a) (idx b)

/-- Coordinates of an array. -/
def Idx (a : Mat) := idx a

instance (a : Mat) : Fintype (Idx a) := idxFinite a
instance (a : Mat) : DecidableEq (Idx a) := Classical.typeDecidableEq _

namespace Mat

def one : Mat := Outline.u
def prod (a b : Mat) : Mat := Outline.p a b
def keys (K : Finset Key) : Mat := Outline.k K

variable {a b c : Mat}

/-- Matrix entries of a morphism. -/
def get (f : Mor a b) : Idx b → Idx a → ℚ := f

/-- Morphism from entries. -/
def of (v : Idx b → Idx a → ℚ) : Mor a b := v

@[simp] theorem get_of (v : Idx b → Idx a → ℚ) : get (of v) = v := rfl

theorem ext {f g : Mor a b} (h : ∀ i j, get f i j = get g i j) : f = g :=
  show get f = get g from funext fun i => funext (h i)

@[simp] theorem get_aid (i j : Idx a) :
    get (aid a) i j = if i = j then 1 else 0 :=
  (Matrix.one_apply (i := i) (j := j))

theorem get_seq (f : Mor a b) (g : Mor b c) (i j) :
    get (f ≫ₐ g) i j = ∑ k, get g i k * get f k j := rfl

@[simp] theorem get_zero (i : Idx b) (j : Idx a) : get 0 i j = 0 := rfl
@[simp] theorem get_add (f g : Mor a b) (i j) :
    get (f + g) i j = get f i j + get g i j := rfl
@[simp] theorem get_neg (f : Mor a b) (i j) : get (-f) i j = -get f i j := rfl


instance : IsEmpty (Idx (0 : Mat)) := inferInstanceAs (IsEmpty Empty)
instance : Unique (Idx one) := inferInstanceAs (Unique Unit)

/-- `Sum.inl`. -/
def left (i : Idx a) : Idx (bip a b) := .inl i
/-- `Sum.inr`. -/
def right (j : Idx b) : Idx (bip a b) := .inr j

@[simp] theorem left_eq (i j : Idx a) :
    left (b := b) i = left j ↔ i = j := Sum.inl.injEq .. |>.to_iff
@[simp] theorem right_eq (i j : Idx b) :
    right (a := a) i = right j ↔ i = j := Sum.inr.injEq .. |>.to_iff
@[simp] theorem left_ne_right (i : Idx a) (j : Idx b) :
    left i ≠ right j := Sum.inl_ne_inr
@[simp] theorem right_ne_left (i : Idx b) (j : Idx a) :
    right i ≠ left j := (left_ne_right _ _).symm

@[elab_as_elim] def bipCases {motive : Idx (bip a b) → Sort*}
    (inl : ∀ i, motive (left i)) (inr : ∀ j, motive (right j)) :
    ∀ k, motive k :=
  Sum.rec inl inr

@[simp] theorem get_fst (i : Idx a) (j : Idx (bip a b)) :
    get bip.fst i j = if left i = j then 1 else 0 := by
  cases j using bipCases
  · simp only [left_eq]
    exact get_aid ..
  · rw [ite_eq_right (left_ne_right _ _)]; rfl

@[simp] theorem get_snd (i : Idx b) (j : Idx (bip a b)) :
    get bip.snd i j = if right i = j then 1 else 0 := by
  cases j using bipCases
  · rw [ite_eq_right (right_ne_left _ _)]; rfl
  · simp only [right_eq]
    exact get_aid ..

@[simp] theorem get_inl (i : Idx (bip a b)) (j : Idx a) :
    get bip.inl i j = if i = left j then 1 else 0 := by
  cases i using bipCases
  · simp only [left_eq]
    exact get_aid ..
  · rw [ite_eq_right (right_ne_left _ _)]; rfl

@[simp] theorem get_inr (i : Idx (bip a b)) (j : Idx b) :
    get bip.inr i j = if i = right j then 1 else 0 := by
  cases i using bipCases
  · rw [ite_eq_right (left_ne_right _ _)]; rfl
  · simp only [right_eq]
    exact get_aid ..

end Mat

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
