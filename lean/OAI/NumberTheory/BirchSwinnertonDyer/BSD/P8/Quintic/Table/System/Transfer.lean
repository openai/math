module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table.System
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Formal row criterion for full rank
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table

namespace System

variable {A B : Type} [Zero A] [Neg A] [Add A] [Zero B] [Neg B] [Add B]

/-- Transfer, used both for the symbolic row and for packed computation. -/
structure Transfer (R : A → B → Prop) (v : Slot → A) (w : Slot → B) : Prop where
  zero : R 0 0
  neg {a b} : R a b → R (-a) (-b)
  add {a b c d} : R a b → R c d → R (a+c) (b+d)
  entries (i) : R (v i) (w i)

namespace Transfer
variable {R : A → B → Prop} {v : Slot → A} {w : Slot → B} (h : Transfer R v w)
include h

private lemma token_rel (i) : R (token v i) (token w i) := by
  dsimp only [token]
  split_ifs
  · exact h.zero
  · exact h.entries _
  · exact h.neg (h.entries _)

private lemma link_rel (i j) : R (link v i j) (link w i j) := h.token_rel _

lemma row_rel (i) : R (row v i) (row w i) := by
  dsimp only [row, link]
  split_ifs
  all_goals
    repeat' first
      | with_reducible apply h.add
      | with_reducible apply h.neg
      | exact h.token_rel _

lemma run_rel (i c d) : R (run v i c d) (run w i c d) := by
  induction i generalizing c d with
  | zero => exact h.zero
  | succ i ih =>
    dsimp only [run]
    split_ifs
    · exact h.zero
    · exact h.add (h.link_rel c d) (h.neg (ih _ _))

end Transfer

open Matrix

private def mat (pick : Slot → ℕ) : Matrix Slot Slot ℤ :=
  of fun i => row (fun j l => if l = j then 1 else 0) (pick i)

private lemma output {K : Type} [CommRing K] (pick : Slot → ℕ) (x : Slot → K) (i : Slot) :
    ((mat pick).map (Int.castRingHom K) *ᵥ x) i = row x (pick i) := by
  let R (a : Slot → ℤ) (b : K) := ∑ j, (a j : K) * x j = b
  have tr : Transfer R (fun j l => if l = j then 1 else 0) x := by
    constructor
    · simp [R]
    · rintro a _ rfl
      simp [R]
    · rintro a _ c _ rfl rfl
      simp [R, add_mul, Finset.sum_add_distrib]
    · simp [R, apply_ite]
  exact tr.row_rel (pick i)

local notation "k" => ZMod 3

structure Certificate (pick : Slot → ℕ) (v : Slot → Slot → k) : Prop where
  pivots (i j : Slot) : j ≤ i → (row (v j) (pick i) ≠ 0 ↔ j = i)
  table_fit (i : Slot) : row table (pick i) = if pick i = 0 then 1 else 0

namespace Certificate

variable {pick : Slot → ℕ} {v : Slot → Slot → k} (h : Certificate pick v)
include h

private lemma nonzero : (mat pick).det ≠ 0 := by
  let X := (Int.castRingHom k).mapMatrix (mat pick)
  let Y : Matrix Slot Slot k := of fun i j => v j i
  have e (i j) : (X * Y) i j = row (v j) (pick i) := output pick (v j) i
  have tri : (X * Y).BlockTriangular id := by
    intro i j hlt
    rw [e]
    exact not_ne_iff.mp (mt (h.pivots _ _ hlt.le).mp hlt.ne)
  have hn : (X * Y).det ≠ 0 := by
    rw [_root_.Matrix.det_of_isUpperTriangular tri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by rw [e]; exact (h.pivots i i le_rfl).mpr rfl)
  unfold X at hn
  rw [det_mul, ← RingHom.map_det] at hn
  intro h0
  exact hn (by rw [h0, map_zero, zero_mul])

lemma path_value {M : ℚ → ℂ} (hm : Symbols M)
    (a b : ℤ) (c d : ℕ) (hd : d < c) (he : a*d-b*c=1) :
    M (a/c) = path c d * M (1/8) := by
  let x : Slot → ℂ := fun i => table i * M (1/8)
  have tr : Transfer (fun (i : ℤ) z => i * M (1/8) = z) table x := by
    constructor
    · simp
    · rintro _ _ rfl; simp
    · rintro _ _ _ _ rfl rfl; simp [add_mul]
    · exact fun _ => rfl
  have ok : IsUnit ((Int.castRingHom ℂ).mapMatrix (mat pick)) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr h.nonzero
  have eq : samples M = x := by
    refine mulVec_injective_of_isUnit ok (funext fun i =>
      (output pick _ i).trans (Eq.trans ?_ (output pick x i).symm))
    rw [rows hm, ← tr.row_rel, h.table_fit]
    split_ifs <;> simp
  rw [← run_samples hm a b c c d le_rfl hd he, eq]
  exact (tr.run_rel c c d).symm

end Certificate
end System
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table
