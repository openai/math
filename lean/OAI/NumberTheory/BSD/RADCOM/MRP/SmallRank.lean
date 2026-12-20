module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Shear
public import Mathlib.Analysis.Real.Sqrt

/-!
# Rank-sensitive shear bound

Rows compose additively in squared shear cost thanks to commuting
quadrilateral inequality, and invariance under flipping row signs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet Sheet.Arr Sheet.Ob OAI.NumberTheory.HeckeWeil.AR Pack

universe u
variable {C : Sheet} [C.Tensor] {I : Type u} {P : Pack C I}

namespace Table

/-- Relative rank bound at every pair. -/
def SmallRank [C.Length] (x : Table P) (δ : ℝ) : Prop :=
  ∀ i j, len (x.arr i j) ≤ δ * (P.obj i j).rk

theorem smallRank_one [C.Length] (x : Table P) : x.SmallRank 1 := by
  intro i j
  rw [one_mul, ← x.tgt_arr]
  exact len_le_tgt _

def rows (P : Pack C I) (u : I → Bool) : L P :=
  fun i => if u i then 1 else 0

def cols (P : Pack C I) (v : I → Bool) : R P :=
  fun j => if v j then 1 else 0

omit [C.Tensor] in
theorem rows_sq (u : I → Bool) : rows P u * rows P u = rows P u := by
  funext i
  cases h : u i <;> simp [rows, h]

omit [C.Tensor] in
theorem cols_sq (u : I → Bool) : cols P u * cols P u = cols P u := by
  funext j
  cases h : u j <;> simp [cols, h]

theorem arr_rows_mul (u : I → Bool) (x : Table P) (i j : I) :
    (left P (rows P u) * x).arr i j =
      if u i then x.arr i j else (P.obj i j).zero (P.obj i j) := by
  rw [arr_mul, arr_left, rows]
  split
  · rwₒ [Hom.arr_one, ← id_mul, id_comp]
  · rw [Hom.arr_zero, zero_mul_arr, tgt_id, zero_comp, src_arr]
    rfl

theorem arr_cols_mul (u : I → Bool) (x : Table P) (i j : I) :
    (right P (cols P u) * x).arr i j =
      if u j then x.arr i j else (P.obj i j).zero (P.obj i j) := by
  rw [arr_mul, arr_right, cols]
  split
  · rwₒ [Hom.arr_one, ← id_mul, id_comp]
  · rw [Hom.arr_zero, mul_zero_arr, tgt_id, zero_comp, src_arr]
    rfl

theorem arr_shear_sub (x : Table P) (i j : I) :
    (shear x).arr i j - ((P*bit).obj i j).id =
      (P.fork i j).i0 ⊚ x.arr i j ⊚ (P.fork i j).p1 := by
  change (shear x - 1).arr i j = _
  have e : shear x - 1 = block 0 x 0 0 := by
    rw [shear, ← block_one, block_sub_block, sub_self, sub_zero, sub_zero]
  rw [e, arr_block, arr_zero]
  simp only [Fork.mat, zero_comp, comp_zero, add_zero_arr]
  rwₒ [add_comm_of, add_zero_arr]

theorem arr_shear_zero (x : Table P) (i j : I)
    (h : x.arr i j = (P.obj i j).zero (P.obj i j)) :
    (shear x).arr i j = ((P*bit).obj i j).id := by
  rw [shear, arr_block, h]
  exact (P.fork i j).diag_id

theorem len_shear_sub [C.Length] (x : Table P) (i j : I) :
    len ((shear x).arr i j - ((P*bit).obj i j).id) = len (x.arr i j) := by
  rwₒ [arr_shear_sub, (P.fork i j).mono_i0.len_comp, (P.fork i j).epi_p1.len_comp]

end Table

open Table
namespace Fee
variable [C.Length] [C.Rectangle] [C.ProductLength]
variable [Fintype I] {b : ℝ} (F : Fee C I b)

theorem s_quadr (x y : Table P) :
    F.s (x+y) ^ 2 + F.s (x-y) ^ 2 ≤ 2 * (F.s x ^ 2 + F.s y ^ 2) := by
  by_cases hp : P.Live
  · have live := hp.mul (Q := bit) live_bit
    unfold s
    rw [F.d_live live, F.d_live live, F.d_live live, F.d_live live, sub_eq_add_neg,
      shear_add, shear_add]
    exact (F.quadr live (auto_shear x) (auto_shear y) (auto_shear (-y))
      (fun i j => by rw [← arr_mul, ← arr_mul, ← shear_add, ← shear_add, add_comm])
      (fun i j => by rw [← arr_mul, ← shear_add, neg_add_cancel, shear_zero, arr_one]) : _)
  · simp [F.s_dead hp]

variable {δ : ℝ}

private theorem s_row (x : Table P) (hδ : 0 ≤ δ) (h : x.SmallRank δ) (i₀ : I)
    (u : I → Bool) (hu : ∀ i, u i = true ↔ i = i₀) :
    F.s (Table.left P (rows P u) * x) ^ 2 ≤ δ / Fintype.card I := by
  by_cases hp : P.Live
  · rw [s, F.d_live (hp.mul live_bit)]
    apply F.row i₀ (hp.mul live_bit) (auto_shear _) hδ
    · intro i hi j
      apply arr_shear_zero
      rw [arr_rows_mul, ite_eq_right ((hu i).not.mpr hi)]

    · intro j
      rw [len_shear_sub, arr_rows_mul, ite_eq_left ((hu i₀).mpr rfl), rk_obj_mul, rk_obj_bit]
      apply (h i₀ j).trans
      apply mul_le_mul_of_nonneg_left _ hδ
      rw [mul_two]
      exact le_add_of_nonneg_right (rk_nonneg _)
  · rw [F.s_dead hp, zero_pow (by decide : 2 ≠ 0)]
    positivity

variable [C.Ranked]

private theorem s_row_add (x : Table P) (u v w t : L P)
    (h : w = u + v) (k : u - v = t * w) (e : t*t = 1) :
    F.s (Table.left P w * x) ^ 2 ≤
      F.s (Table.left P u * x) ^ 2 + F.s (Table.left P v * x) ^ 2 := by
  have ha : (Table.left P t).Auto :=
    auto_of_sq (by rw [← map_mul, e, map_one])
  have q := F.s_quadr (Table.left P u * x) (Table.left P v * x)
  rw [← add_mul, ← map_add, ← h, ← sub_mul, ← map_sub, k, map_mul, mul_assoc,
    F.s_left_mul ha (isLeft_left t)] at q
  linarith only [q]

theorem s_le_sqrt [Nonempty I] (x : Table P)
    (hδ : 0 ≤ δ) (h : x.SmallRank δ) : F.s x ≤ Real.sqrt δ := by
  classical
  let r (s : Finset I) := rows P (fun i => decide (i ∈ s))
  have bound (s : Finset I) :
      F.s (Table.left P (r s) * x) ^ 2 ≤ s.card * (δ / Fintype.card I) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : r ∅ = 0 := by funext; simp [r, rows]
      simp [e]
    | @insert i s hi ih =>
      let one : I → Bool := fun j => decide (j = i)
      let t : L P := fun j => if j = i then -1 else 1
      apply le_trans (F.s_row_add x (r s) (rows P one) (r (insert i s)) t ?_ ?_ ?_)
      · rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add ih (F.s_row x hδ h i one (by simp [one]))
      · funext j
        by_cases hj : j = i
        · subst j; simp [r, rows, one, hi]
        · simp [r, rows, one, hj]
      · funext j
        by_cases hj : j = i
        · subst j; simp [r, rows, one, t, hi]
        · simp [r, rows, one, t, hj]
      · funext j
        by_cases hj : j = i <;> simp [t, hj]
  apply Real.le_sqrt_of_sq_le
  have e : r Finset.univ = 1 := by funext; simp [r, rows]
  have k : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  simpa [e, mul_div_cancel₀ δ k.ne'] using bound Finset.univ

end Fee
end OAI.NumberTheory.BSD.RADCOM.MRP
