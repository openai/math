module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Port
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

/-!
# Algebra for the swap argument

To certify distance (and longitude) invariance under elementary shears, we
will build `Moves` between disjoint ports in a large stack. We compose them
when source and final target are disjoint. This will give the signed swap
itself so we will not need a long near-parallel argument for the metric lower
bound; in particular the *unordered* external-scalar shears matter here.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
namespace port

open Matrix

variable {R I J K L : Type} [Ring R] [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
variable (H : Subgroup (Matrix K K R)ˣ)

/-- One can shear by A. -/
def Move (s : I ↪ K) (t : J ↪ K) (A : Matrix J I R) : Prop :=
  ∃ h : Apart s t, shear h A ∈ H

/-- One can shear by any A. -/
def Open (s : I ↪ K) (t : J ↪ K) : Prop := ∀ A, Move H s t A

variable {H} {s : I ↪ K} {t : J ↪ K} {A B : Matrix J I R}

lemma Move.apart (a : Move H s t A) : Apart s t := a.choose

lemma Move.mem (a : Move H s t A) : shear a.apart A ∈ H := a.choose_spec

lemma Move.zero (h : Apart s t) : Move H s t 0 := ⟨h, by rw [shear_zero]; exact H.one_mem⟩

lemma Move.add (a : Move H s t A) (b : Move H s t B) : Move H s t (A+B) :=
  ⟨a.apart, by rw [shear_add]; exact H.mul_mem a.mem b.mem⟩

lemma Move.neg (a : Move H s t A) : Move H s t (-A) :=
  ⟨a.apart, by rw [shear_neg]; exact H.inv_mem a.mem⟩

lemma Move.sum [Fintype L] {A : L → Matrix J I R} (h : Apart s t)
    (g : ∀ i, Move H s t (A i)) : Move H s t (∑ i, A i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero h) (fun i _ => g i)

variable [Fintype L]

lemma Move.as_col [DecidableEq I] {A : Matrix J L R} (i : L ↪ I)
    (a : Move H (i.trans s) t A) (h : Apart s t) :
    Move H s t (A * get R i) := by
  have e : shear h (A * get R i) = shear a.apart A :=
    Units.ext <| by rw [val_shear, val_shear, send_col]
  exact ⟨h, e.symm ▸ a.mem⟩

lemma Move.as_row [DecidableEq J] {A : Matrix L I R} (j : L ↪ J)
    (a : Move H s (j.trans t) A) (h : Apart s t) :
    Move H s t (put R j * A) := by
  have e : shear h (put R j * A) = shear a.apart A :=
    Units.ext <| by rw [val_shear, val_shear, send_row]
  exact ⟨h, e.symm ▸ a.mem⟩

lemma Open.col (a : Open H s t) (i : L ↪ I) : Open H (i.trans s) t := by
  classical
  intro A
  have g := a (A * get R i)
  have h : Apart (i.trans s) t := fun _ _ => g.apart _ _
  have e : shear g.apart (A * get R i) = shear h A :=
    Units.ext <| by rw [val_shear, val_shear, send_col]
  exact ⟨h, e ▸ g.mem⟩

lemma Open.row (a : Open H s t) (j : L ↪ J) : Open H s (j.trans t) := by
  classical
  intro A
  have g := a (put R j * A)
  have h : Apart s (j.trans t) := fun _ _ => g.apart _ _
  have e : shear g.apart (put R j * A) = shear h A :=
    Units.ext <| by rw [val_shear, val_shear, send_row]
  exact ⟨h, e ▸ g.mem⟩

lemma Open.of_cols (h : ∀ i, Open H (one (s i)) t) : Open H s t := by
  classical
  intro A
  have d : Apart s t := fun i _ => (h i 0).apart () _
  rw [← Matrix.mul_one A, ←sum_diag_port, Matrix.mul_sum]
  refine Move.sum d fun i => ?_
  rw [←Matrix.mul_assoc]
  exact Move.as_col _ (h i _) d

lemma Open.of_rows (h : ∀ j, Open H s (one (t j))) : Open H s t := by
  classical
  intro A
  have d : Apart s t := fun i j => (h j 0).apart i ()
  rw [← Matrix.one_mul A, ←sum_diag_port, Matrix.sum_mul]
  refine Move.sum d fun j => ?_
  rw [Matrix.mul_assoc]
  exact Move.as_row _ (h j _) d

lemma Move.trans {u : L ↪ K} {B : Matrix L J R}
    (a : Move H s t A) (b : Move H t u B) (d : Apart s u) :
    Move H s u (B * A) := by
  let X := shear a.apart A
  let Y := shear b.apart B
  let Z := shear d (B*A)
  have eq : Z * X * Y = Y * X := by
    apply Units.ext
    dsimp only [Units.val_mul, Z, Y, X]
    rw [val_shear, val_shear, val_shear]
    simp only [mul_add, add_mul, mul_one, one_mul, d.send_mul_send,
      a.apart.send_mul_send, send_mul_send, add_zero]
    ac_rfl
  have e : Z = Y * X * Y⁻¹ * X⁻¹ := by
    rw [←eq, mul_inv_cancel_right, mul_inv_cancel_right]
  refine ⟨d, ?_⟩
  change Z ∈ H
  rw [e]
  exact H.mul_mem (H.mul_mem (H.mul_mem b.mem a.mem) (H.inv_mem b.mem)) (H.inv_mem a.mem)

lemma Open.post_cols [DecidableEq J] {c : Unit ↪ K}
    (a : Open H s c) (Y : (Matrix J J R)ˣ)
    (b : ∀ j, Move H c t (Y.val * put R (one j))) (d : Apart s t) :
    Open H s t := by
  intro A
  have e : A = Y.val * 1 * (Y⁻¹.val * A) := by
    rw [Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [e, ←sum_diag_port, Matrix.mul_sum, Matrix.sum_mul]
  refine Move.sum d fun j => ?_
  rw [←Matrix.mul_assoc Y.val, Matrix.mul_assoc (Y.val * _)]
  exact (a _).trans (b j) d

lemma Open.pre_rows [DecidableEq I] {c : Unit ↪ K}
    (a : Open H c t) (X : (Matrix I I R)ˣ)
    (b : ∀ i, Move H s c (get R (one i) * X.val)) (d : Apart s t) :
    Open H s t := by
  intro A
  have e : A = (A * X⁻¹.val) * (1 * X.val) := by
    rw [Matrix.one_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  rw [e, ←sum_diag_port, Matrix.sum_mul, Matrix.mul_sum]
  refine Move.sum d fun i => ?_
  rw [Matrix.mul_assoc _ _ X.val, ←Matrix.mul_assoc]
  exact (b i).trans (a _) d

lemma Open.post_iso [DecidableEq J] {c : J ↪ K}
    (a : Open H s c) (Y : (Matrix J J R)ˣ) (b : Move H c t Y.val) (d : Apart s t) :
    Open H s t := by
  intro A
  have e : A = Y.val * (Y⁻¹.val * A) := by
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [e]
  exact (a _).trans b d

lemma Open.pre_iso [DecidableEq I] {c : I ↪ K}
    (a : Open H c t) (X : (Matrix I I R)ˣ) (b : Move H s c X.val) (d : Apart s t) :
    Open H s t := by
  intro A
  have e : A = (A * X⁻¹.val) * X.val := by
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  rw [e]
  exact b.trans (a _) d

variable [DecidableEq I] {t' : I ↪ K}

/-- Signed swap interchanging the two ports (`s` bits arrive positively at `t'`). -/
def swap (h : Apart s t') : (Matrix K K R)ˣ :=
  shear h 1 * shear h.symm (-1) * shear h 1

lemma Open.swap_mem (a : Open H s t') (b : Open H t' s) :
    swap (a 0).apart ∈ H :=
  H.mul_mem (H.mul_mem (a _).mem (b _).mem) (a _).mem

lemma map_val_swap (h : Apart s t') {S : Type} [Ring S] (f : R →+* S) :
    (swap h).val.map f = (swap (R := S) h).val := by
  simp only [swap, Units.val_mul, Matrix.map_mul, map_val_shear]
  rw [Matrix.map_neg, Matrix.map_one] <;> simp

lemma swap_formula (h : Apart s t') :
    (swap (R := R) h).val =
      1 - send s s 1 - send t' t' 1 + send s t' 1 - send t' s 1 := by
  simp only [swap, Units.val_mul, val_shear, mul_add, add_mul, mul_one, one_mul,
    h.send_mul_send, send_mul_send]
  simp only [map_neg]
  abel

end port

end OAI.NumberTheory.Langlands.BlochKato.Cal
