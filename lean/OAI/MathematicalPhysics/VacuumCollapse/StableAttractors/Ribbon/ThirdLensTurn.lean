module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorNorm

/-!
# Turning the tube coordinates

Elementary API for the transverse index inclusion `tx` and the block
rotation `turn` (on the two transverse axes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

public section
noncomputable section

/-- Split a four-index into u, transverse, and final. -/
@[elab_as_elim]
lemma tx_cases {motive : Fin 4 → Prop} (i : Fin 4)
    (zero : motive 0) (tx : ∀ j, motive (tx j)) (last : motive 3) : motive i :=
  Fin.cases zero (fun j => Fin.lastCases last tx j) i

lemma sum_tx {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ i, f i = f 0 + (∑ j, f (tx j)) + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]; rfl

lemma tx_ne_zero (i : Fin 2) : tx i ≠ 0 := Fin.succ_ne_zero _

lemma tx_ne_last (i : Fin 2) : tx i ≠ 3 := by fin_cases i <;> decide

lemma tx_inj {i j : Fin 2} : tx i = tx j ↔ i = j := by simp [tx]

section
variable {α : Type*} (u : α) (x : Fin 2 → α) (t : α)

lemma ixt_zero : ixt u x t 0 = u := rfl

lemma ixt_tx (i : Fin 2) : ixt u x t (tx i) = x i := by simp [ixt, tx]

lemma ixt_last : ixt u x t 3 = t := rfl

end

lemma xx_ixt (u : ℝ) (x : X 2) (t : ℝ) : xx (ixt u x t) = x :=
  funext (ixt_tx _ _ _)

section
variable (O : Mat 2) (x : X 4)

lemma turn_zero : turn O x 0 = x 0 := rfl

lemma turn_tx (i : Fin 2) : turn O x (tx i) = O.mv (xx x) i := ixt_tx ..

lemma turn_last : turn O x 3 = x 3 := rfl

lemma xx_turn : xx (turn O x) = O.mv (xx x) := xx_ixt ..

/-- Block rotation matrix. -/
@[expose] def turnM : Mat 4 :=
  ixt (fun j => if j = 0 then 1 else 0)
    (fun i => ixt 0 (O i) 0)
    (fun j => if j = 3 then 1 else 0)

lemma turnM_zero (j) : turnM O 0 j = if j = 0 then 1 else 0 := rfl

lemma turnM_last (j) : turnM O 3 j = if j = 3 then 1 else 0 := rfl

lemma turnM_tx (i : Fin 2) : turnM O (tx i) = ixt 0 (O i) 0 := ixt_tx ..

attribute [local simp] turnM_zero turnM_tx turnM_last tx_ne_zero tx_ne_last tx_inj
  ixt_zero ixt_tx ixt_last

lemma turnM_mv : (turnM O).mv x = turn O x := by
  funext i
  cases i using tx_cases with
  | zero => simp [Mat.mv, turn_zero]
  | tx i => simp [turn_tx, Mat.mv, sum_tx, xx]
  | last => simp [Mat.mv, turn_last]

lemma turnM_tp : (turnM O).tp = turnM O.tp := by
  funext i j
  cases i using tx_cases <;> cases j using tx_cases <;> simp [Mat.tp]

lemma turnM_col_zero (i) : turnM O i 0 = if i = 0 then 1 else 0 :=
  congrFun (congrFun (turnM_tp O) 0) i

lemma turnM_col_last (i) : turnM O i 3 = if i = 3 then 1 else 0 :=
  congrFun (congrFun (turnM_tp O) 3) i

lemma turn_eq : turn O = (turnM O).mv := (funext (turnM_mv O)).symm

lemma turn_reg (k : ℕ∞) : CAt k (turn O) x := by
  rw [turn_eq]
  exact (turnM O).clm.contDiff.contDiffAt

lemma jac_turn : jac (turn O) x = turnM O := by
  rw [turn_eq, jac_mat]

lemma turn_turn (O' : Mat 2) : turn O (turn O' x) = turn (O.mm O') x := by
  change ixt (x 0) _ (x 3) = _
  rw [xx_turn, ← Mat.mm_mv]
  rfl

lemma turn_one : turn (Mat.one 2) x = x := by
  funext i
  cases i using tx_cases
  · rfl
  · rw [turn_tx, Mat.one_mv]; rfl
  · rfl

lemma turnM_mm (O' : Mat 2) : (turnM O).mm (turnM O') = turnM (O.mm O') := by
  apply Mat.ext_mv; intro
  rw [Mat.mm_mv, turnM_mv O', turnM_mv, turn_turn, turnM_mv]

lemma turnM_one : turnM (Mat.one 2) = Mat.one 4 := by
  apply Mat.ext_mv; intro; rw [turnM_mv, turn_one, Mat.one_mv]

lemma turnM_orth (h : O.tp.mm O = Mat.one 2) :
    (turnM O).tp.mm (turnM O) = Mat.one 4 := by
  rw [turnM_tp, turnM_mm, h, turnM_one]

end

/-- Sup norm estimate for orthogonal matrices. -/
lemma orth_norm {n : ℕ} (A : Mat n) (h : A.tp.mm A = Mat.one n) :
    ‖A‖ ≤ 1 := by
  refine Mat.norm_le zero_le_one fun i j => ?_
  have he := congrFun (congrFun h j) j
  rw [Mat.one_apply, ite_eq_left rfl] at he
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, sq, ← he]
  exact Finset.single_le_sum (f := fun k => A k j * A k j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

lemma orth_mv_norm {O : Mat 2} (h : O.tp.mm O = Mat.one 2) (x : X 2) :
    ‖O.mv x‖ ≤ 2 * ‖x‖ := by
  refine (O.norm_mv_le x).trans ?_
  rw [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (orth_norm O h)) zero_le_two

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
