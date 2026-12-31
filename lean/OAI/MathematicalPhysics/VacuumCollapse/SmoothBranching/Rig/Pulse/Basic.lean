module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Gauged pulse: tensor conventions (Mj, Mk)

The ten packing coordinates from EAlg, their GL action, Frobenius metric `W`, TT screens,
quarter-turn symmetry. The covariant choice of gauge weights A,B given a timelike direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Matrix EAlg
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff

sb_fix_matrix

/-! ## Ten-component algebra -/

local notation "H" => Ten ℝ
local notation "M" => Mat 4 4
local notation "D" => Mat 10 10

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} {s : Set E} {x : E}

variable {p q : ℕ}

/-- Linear map in columns. -/
def matOf (f : V p → V q) : Mat q p :=
  of fun i j => f (Pi.single j 1) i

lemma matOf_mulVec (f : V p → V q)
    (fa : ∀ a b, f (a + b) = f a + f b)
    (fs : ∀ (r : ℝ) a, f (r • a) = r • f a)
    (v : V p) : matOf f *ᵥ v = f v :=
  LinearMap.toMatrix'_mulVec { toFun := f, map_add' := fa, map_smul' := fs } v

lemma smooth_matOf {f : E → V p → V q}
    (hf : ∀ v, ContDiffWithinAt ℝ n (fun x => f x v) s x) :
    ContDiffWithinAt ℝ n (fun x => matOf (f x)) s x :=
  contDiffWithinAt_matrix.mpr fun i _ => contDiffWithinAt_pi.mp (hf _) i

lemma smooth_vecMulVec {f : E → V p} {g : E → V q}
    (hf : ContDiffWithinAt ℝ n f s x) (hg : ContDiffWithinAt ℝ n g s x) :
    ContDiffWithinAt ℝ n (fun x => vecMulVec (f x) (g x)) s x :=
  contDiffWithinAt_matrix.mpr fun i j =>
    (contDiffWithinAt_pi.mp hf i).mul (contDiffWithinAt_pi.mp hg j)

/-- Euclidean (Frobenius) Gram form on symmetric matrices in packing coordinates. -/
def W : D := matOf fun h => dualTen (mat h)

lemma W_mulVec (h : H) : W *ᵥ h = dualTen (mat h) := by
  apply matOf_mulVec
  · intro a b; rw [map_add, map_add]
  · intro a b; rw [map_smul, map_smul]

lemma dualMat_W (h : H) : dualMat (W *ᵥ h) = mat h := by
  rw [W_mulVec, dualMat_dualTen_of_isSymm (isSymm_mat h)]

lemma W_ten (g : M) : W *ᵥ ten g = dualTen g := by
  apply dualMat_injective
  rw [dualMat_W, mat_ten, dualMat_dualTen]

lemma dualTen_dot_trace (g : M) (h : H) :
    dualTen g ⬝ᵥ h = (g * mat h).trace := by
  rw [dualTen_dot]
  apply Finset.sum_congr rfl; intro i _
  rw [diag_apply, mul_apply]
  apply Finset.sum_congr rfl; intro j _
  rw [mat_apply, ix_swap]

lemma bil_W (h k : H) : bil W h k = (mat h * mat k).trace := by
  rw [bil, W_mulVec, dotProduct_comm, dualTen_dot_trace, trace_mul_comm]

lemma W_pos : W.PosDef := by
  let d : H := pack (fun i j => if i = j then 1 else 2)
    fun i j => by simp only [eq_comm (a := i)]
  have w : W = diagonal d := by
    apply ext_iff_mulVec.mpr; intro h
    apply ten_ext; intro i j
    rw [W_mulVec, dualTen_ix, mulVec_diagonal]
    simp only [mat_apply, d, pack_ix]
    split
    · exact (one_mul _).symm
    · rw [ix_swap j, two_mul]
  rw [w]; apply PosDef.diagonal
  intro i
  induction i using ix_induction
  simp only [d, pack_ix]
  split
  · exact one_pos
  · exact zero_lt_two

lemma inv_W_dualTen (g : M) : W⁻¹ *ᵥ dualTen g = ten g := by
  rw [← W_ten, inv_mulVec_mulVec₀ W_pos.det_ne]

lemma transpose_W : Wᵀ = W := W_pos.isSymm

/-- Metric pullback as an action on symmetric matrices. -/
def action (S : M) : D := matOf fun h => ten (pull (mat h) S)

lemma action_mulVec (S : M) (h : H) :
    action S *ᵥ h = ten (pull (mat h) S) := by
  apply matOf_mulVec
  · intro a b; rw [map_add, add_pull, map_add]
  · intro a b; rw [map_smul, smul_pull, map_smul]

lemma mat_action (S : M) (h : H) :
    mat (action S *ᵥ h) = pull (mat h) S := by
  rw [action_mulVec, mat_ten_of_isSymm ((isSymm_mat h).pull _)]

lemma action_one : action 1 = 1 := by
  apply ext_iff_mulVec.mpr; intro h
  rw [action_mulVec, pull_one, ten_mat, one_mulVec]

lemma action_mul (S T : M) : action (S * T) = action T * action S := by
  apply ext_iff_mulVec.mpr; intro h
  apply mat_injective
  rw [← mulVec_mulVec, mat_action, mat_action, mat_action, pull_mul]

lemma action_smul (r : ℝ) (S : M) :
    action (r • S) = r ^ 2 • action S := by
  apply ext_iff_mulVec.mpr; intro h
  rw [action_mulVec, smul_mulVec, action_mulVec, pull_smul, map_smul]

lemma action_det_ne {S : M} (h : S.det ≠ 0) : (action S).det ≠ 0 :=
  (isUnit_det_of_left_inverse (B := action S⁻¹) (by
    rw [← action_mul, mat_mul_inv h, action_one])).ne_zero

lemma action_inv {S : M} (h : S.det ≠ 0) : action S⁻¹ = (action S)⁻¹ :=
  (inv_eq_left_inv (by rw [← action_mul, mat_mul_inv h, action_one])).symm

lemma action_adjoint (S : M) (h k : H) :
    bil W (action S *ᵥ h) k = bil W h (action Sᵀ *ᵥ k) := by
  rw [bil_W, bil_W, mat_action, mat_action, pull, pull,
    transpose_transpose, mul_assoc, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

lemma transpose_action_W (S : M) :
    (action S)ᵀ * W = W * action Sᵀ :=
  bil_ext fun h k => by rw [← bil_mulVec_left, ← bil_mulVec_right, action_adjoint]

lemma dualMat_transpose_action (S : M) (h : H) :
    dualMat ((action S)ᵀ *ᵥ h) = pull (dualMat h) Sᵀ := by
  obtain ⟨h, rfl⟩ := mulVec_surjective_iff_det_ne.mpr W_pos.det_ne h
  rw [mulVec_mulVec, transpose_action_W, ← mulVec_mulVec,
    dualMat_W, dualMat_W, mat_action]

lemma smooth_action {S : E → M} (h : ContDiffWithinAt ℝ n S s x) :
    ContDiffWithinAt ℝ n (fun x => action (S x)) s x :=
  smooth_matOf fun _ => ten.contDiff.comp_contDiffWithinAt (contDiffWithinAt_const.pull h)

/-! ## TT projection -/

/-- Unit time basis vector. -/
def e₀ : V 4 := tx 1 0

lemma e₀_single : e₀ = Pi.single 0 1 := tx_single_zero 1

lemma tx_dot (t u : ℝ) (v w : V p) :
    tx t v ⬝ᵥ tx u w = t * u + v ⬝ᵥ w := by
  rw [dotProduct, Fin.sum_univ_succ, tx_zero, tx_zero, dotProduct]
  simp only [tx_succ]

/-- Transverse-traceless symmetric tensor in frame, transverse to the direction `w`. -/
structure TT (w : V 3) (h : H) : Prop where
  time : mat h *ᵥ e₀ = 0
  normal : mat h *ᵥ tx 0 w = 0
  trace : (mat h).trace = 0

def screen (w : V 3) : M :=
  1 - vecMulVec e₀ e₀ - vecMulVec (tx 0 w) (tx 0 w)

variable {w : V 3} {h : H}

lemma screen_symm (w : V 3) : (screen w).IsSymm := by
  rw [screen, Matrix.IsSymm, transpose_sub, transpose_sub, transpose_one,
    transpose_vecMulVec, transpose_vecMulVec]

lemma screen_time (w : V 3) : screen w *ᵥ e₀ = 0 := by
  simp [screen, e₀, sub_mulVec, vecMulVec_mulVec, tx_dot]

lemma screen_normal (hw : w ⬝ᵥ w = 1) : screen w *ᵥ tx 0 w = 0 := by
  simp [screen, e₀, sub_mulVec, vecMulVec_mulVec, tx_dot, hw]

lemma screen_trace (hw : w ⬝ᵥ w = 1) : (screen w).trace = 2 := by
  rw [screen, trace_sub, trace_sub, trace_one, trace_vecMulVec, trace_vecMulVec, e₀,
    tx_dot, tx_dot, hw, zero_dotProduct, Fintype.card_fin]
  norm_num

lemma mul_screen {g : M} (ht : g *ᵥ e₀ = 0) (hn : g *ᵥ tx 0 w = 0) :
    g * screen w = g := by
  rw [screen, mul_sub, mul_sub, mul_vecMulVec, mul_vecMulVec, ht, hn,
    zero_vecMulVec, zero_vecMulVec, sub_zero, sub_zero, mul_one]

lemma screen_mul {g : M} (gs : g.IsSymm) (ht : g *ᵥ e₀ = 0) (hn : g *ᵥ tx 0 w = 0) :
    screen w * g = g := by
  apply transpose_injective
  rw [transpose_mul, gs.eq, (screen_symm w).eq, mul_screen ht hn]

lemma screen_idem (hw : w ⬝ᵥ w = 1) : screen w * screen w = screen w :=
  mul_screen (screen_time w) (screen_normal hw)

/-- Frobenius orthogonal projection to TT (for unit direction). -/
def tt (w : V 3) : D :=
  action (screen w) - (2 : ℝ)⁻¹ • vecMulVec (ten (screen w)) (dualTen (screen w))

lemma mat_tt (w : V 3) (h : H) :
    mat (tt w *ᵥ h) = pull (mat h) (screen w) -
      ((2 : ℝ)⁻¹ * (screen w * mat h).trace) • screen w := by
  rw [tt, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dualTen_dot_trace,
    smul_smul, map_sub, map_smul, mat_ten_of_isSymm (screen_symm _), mat_action]

lemma tt_TT (hw : w ⬝ᵥ w = 1) (h : H) : TT w (tt w *ᵥ h) := by
  constructor <;> rw [mat_tt]
  · rw [sub_mulVec, pull_mulVec, smul_mulVec, screen_time,
      mulVec_zero, mulVec_zero, smul_zero, sub_zero]
  · rw [sub_mulVec, pull_mulVec, smul_mulVec, screen_normal hw,
      mulVec_zero, mulVec_zero, smul_zero, sub_zero]
  · rw [trace_sub, trace_smul, pull, (screen_symm _).eq,
      trace_mul_cycle, screen_idem hw, screen_trace hw, smul_eq_mul]
    ring

lemma TT.tt_eq (ht : TT w h) : tt w *ᵥ h = h := by
  apply mat_injective
  rw [mat_tt, pull, (screen_symm _).eq, screen_mul (isSymm_mat h) ht.time ht.normal,
    mul_screen ht.time ht.normal, ht.trace, mul_zero, zero_smul, sub_zero]

lemma tt_idem (hw : w ⬝ᵥ w = 1) : tt w * tt w = tt w :=
  ext_iff_mulVec.mpr fun h => by rw [← mulVec_mulVec, (tt_TT hw h).tt_eq]

lemma transpose_tt_W (w : V 3) : (tt w)ᵀ * W = W * tt w := by
  rw [tt, transpose_sub, transpose_smul, transpose_vecMulVec, sub_mul, mul_sub,
    transpose_action_W, (screen_symm _).eq, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_mul, mul_vecMulVec, ← mulVec_transpose, transpose_W, W_ten]

lemma tt_selfadjoint (w : V 3) (h k : H) :
    bil W (tt w *ᵥ h) k = bil W h (tt w *ᵥ k) := by
  rw [bil_mulVec_left, bil_mulVec_right, transpose_tt_W]

lemma smooth_screen {f : E → V 3} (hf : ContDiffWithinAt ℝ n f s x) :
    ContDiffWithinAt ℝ n (fun x => screen (f x)) s x :=
  contDiffWithinAt_const.sub
    (smooth_vecMulVec (contDiffWithinAt_const.tx hf) (contDiffWithinAt_const.tx hf))

lemma smooth_tt {f : E → V 3} (hf : ContDiffWithinAt ℝ n f s x) :
    ContDiffWithinAt ℝ n (fun x => tt (f x)) s x :=
  (smooth_action (smooth_screen hf)).sub ((contDiffWithinAt_const (c := (2 : ℝ)⁻¹)).smul
    (smooth_vecMulVec (ten.contDiff.comp_contDiffWithinAt (smooth_screen hf))
      (dualTen.contDiff.comp_contDiffWithinAt (smooth_screen hf))))

lemma screen_neg (w : V 3) : screen (-w) = screen w := by
  have : tx 0 (-w) = -tx 0 w := by rw [← tx_neg, neg_zero]
  rw [screen, screen, this, neg_vecMulVec, vecMulVec_neg, neg_neg]

lemma tt_neg (w : V 3) : tt (-w) = tt w := by rw [tt, tt, screen_neg]

lemma pull_screen {S : M} {v : V 3} (hs : Sᵀ * S = 1) (ht : S *ᵥ e₀ = e₀)
    (hn : S *ᵥ tx 0 w = tx 0 v) :
    pull (screen v) S = screen w := by
  have t : Sᵀ *ᵥ e₀ = e₀ :=
    (congrArg _ ht.symm).trans (by rw [mulVec_mulVec, hs, one_mulVec])
  rw [screen, screen, sub_pull, sub_pull, pull_vecMulVec, t, pull_vecMulVec,
    ← hn, mulVec_mulVec, hs, one_mulVec, pull, mul_one, hs]

lemma tt_action {S : M} {v : V 3} (hs : Sᵀ * S = 1) (ht : S *ᵥ e₀ = e₀)
    (hn : S *ᵥ tx 0 w = tx 0 v) :
    tt w * action S = action S * tt v := by
  have hs' : S * Sᵀ = 1 := _root_.mul_eq_one_comm.mp hs
  have e : S * screen w = screen v * S := by
    rw [← pull_screen hs ht hn, pull, ← mul_assoc, ← mul_assoc, hs', one_mul]
  apply ext_iff_mulVec.mpr; intro h
  apply mat_injective
  rw [← mulVec_mulVec, ← mulVec_mulVec, mat_tt, mat_action, mat_action, mat_tt,
    sub_pull, smul_pull, pull_screen hs ht hn, ← pull_mul, ← pull_mul, e]
  have tr : (screen w * pull (mat h) S).trace = (screen v * mat h).trace := by
    rw [pull, ← mul_assoc, trace_mul_cycle, e, ← mul_assoc, mul_assoc (screen v),
      hs', mul_one]
  rw [tr]

/-! ## Quarter-turn -/

local notation "axis" => (Pi.single 0 1 : V 3)

lemma unit_axis_turn : axis ⬝ᵥ axis = 1 := by simp

/-- Positive quarter turn fixing e₁. -/
def turn : Mat 3 3 := !![1, 0, 0; 0, 0, -1; 0, 1, 0]

lemma turn_apply (v : V 3) : turn *ᵥ v = ![v 0, -v 2, v 1] := by
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, turn]

lemma turn_axis : turn *ᵥ axis = axis := by
  rw [turn_apply]
  funext i; fin_cases i <;> simp

lemma turn_dot (v w : V 3) : (turn *ᵥ v) ⬝ᵥ turn *ᵥ w = v ⬝ᵥ w := by
  simp [turn_apply, dotProduct, Fin.sum_univ_succ]
  exact add_comm ..

lemma turn_orth : turnᵀ * turn = 1 := by
  apply bil_ext; intro v w
  rw [bil_one, bil, ← mulVec_mulVec, dot_transpose_mulVec, turn_dot]

lemma turn_sq (v : V 3) :
    turn *ᵥ turn *ᵥ v = (2 * v 0) • axis - v := by
  rw [turn_apply, turn_apply]
  funext i; fin_cases i <;> simp [two_mul]

lemma turn_period : turn ^ 4 = 1 := by
  apply ext_iff_mulVec.mpr; intro v
  rw [show 4 = 2 + 2 from rfl, pow_add, sq, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, turn_sq v, mulVec_sub, mulVec_sub,
    mulVec_smul, turn_axis, mulVec_smul, turn_axis, turn_sq, sub_sub_cancel, one_mulVec]

def turn4 : M := matOf fun z => tx (z 0) (turn *ᵥ sp z)

lemma turn4_apply (z : V 4) :
    turn4 *ᵥ z = tx (z 0) (turn *ᵥ sp z) := by
  apply matOf_mulVec
  · intro a b; rw [Pi.add_apply, sp_add, mulVec_add, tx_add]
  · intro r a; rw [Pi.smul_apply, smul_eq_mul, sp_smul, mulVec_smul, tx_smul]

lemma turn4_tx (t : ℝ) (v : V 3) :
    turn4 *ᵥ tx t v = tx t (turn *ᵥ v) := by
  rw [turn4_apply, tx_zero, sp_tx]

lemma turn4_time : turn4 *ᵥ e₀ = e₀ := by rw [e₀, turn4_tx, mulVec_zero]

lemma turn4_orth : turn4ᵀ * turn4 = 1 := by
  apply bil_ext; intro v w
  rw [bil_one, bil, ← mulVec_mulVec, dot_transpose_mulVec,
    turn4_apply, turn4_apply, tx_dot, turn_dot, ← tx_dot, tx_sp, tx_sp]

lemma turn4_tt (w : V 3) :
    tt w * action turn4 = action turn4 * tt (turn *ᵥ w) :=
  tt_action turn4_orth turn4_time (turn4_tx 0 w)

lemma turn4_period : turn4 ^ 4 = 1 := by
  have step (k : ℕ) (z : V 4) : turn4 ^ k *ᵥ z = tx (z 0) (turn ^ k *ᵥ sp z) := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_mulVec, tx_sp]
    | succ k ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ih, turn4_tx, mulVec_mulVec]
  apply ext_iff_mulVec.mpr; intro z
  rw [step, turn_period, one_mulVec, tx_sp, one_mulVec]

lemma turn4_eta : pull (eta 4) turn4 = eta 4 := by
  apply bil_ext; intro v w
  rw [bil_pull, bil_eta (m := 3), bil_eta (m := 3), turn4_apply, turn4_apply,
    tx_zero, tx_zero, sp_tx, sp_tx, turn_dot]

lemma TT.neg (ht : TT w h) : TT w (-h) := by
  constructor <;> rw [map_neg]
  · rw [neg_mulVec, ht.time, neg_zero]
  · rw [neg_mulVec, ht.normal, neg_zero]
  · rw [trace_neg, ht.trace, neg_zero]

lemma TT.col0 (ht : TT w h) (i : Ix) : mat h i 0 = 0 := by
  have := ht.time
  rw [e₀_single, mulVec_single_one] at this
  exact congrFun this i

lemma TT.col1 (ht : TT axis h) (i : Ix) : mat h i 1 = 0 := by
  have := ht.normal
  rw [tx_single_succ, mulVec_single_one] at this
  exact congrFun this i

lemma TT.diag (ht : TT axis h) : mat h 3 3 = -mat h 2 2 := by
  have := ht.trace
  rw [Matrix.trace, Fin.sum_univ_four, diag_apply, diag_apply, diag_apply, diag_apply,
    ht.col0, ht.col1, zero_add, zero_add] at this
  exact eq_neg_of_add_eq_zero_right this

lemma TT.axis_ext {k : H} (hh : TT axis h) (hk : TT axis k)
    (a : mat h 2 2 = mat k 2 2) (b : mat h 2 3 = mat k 2 3) : h = k := by
  apply mat_injective
  suffices up : ∀ i j, j ≤ i → mat h i j = mat k i j by
    apply Matrix.ext; intro i j
    rcases le_total i j with l|l
    · rw [(isSymm_mat h).apply, (isSymm_mat k).apply, up j i l]
    · exact up _ _ l
  intro i j l; fin_cases j
  · exact (hh.col0 i).trans (hk.col0 i).symm
  · exact (hh.col1 i).trans (hk.col1 i).symm
  · fin_cases i
    · contradiction
    · contradiction
    · exact a
    · rw [(isSymm_mat h).apply, (isSymm_mat k).apply]; exact b
  · fin_cases i
    · contradiction
    · contradiction
    · contradiction
    · change mat h 3 3 = mat k 3 3
      rw [hh.diag, hk.diag, a]

private lemma turn4_col2 : turn4.col 2 = Pi.single 3 1 := by
  have h : turn *ᵥ Pi.single 1 1 = Pi.single 2 1 := by
    rw [turn_apply]; funext i; fin_cases i <;> simp
  have e : Pi.single (2 : Ix) (1 : ℝ) = tx 0 (Pi.single 1 1) :=
    (tx_single_succ 1 (1 : Fin 3)).symm
  rw [← mulVec_single_one, e, turn4_tx, h]
  exact tx_single_succ ..

private lemma turn4_col3 : turn4.col 3 = -Pi.single 2 1 := by
  have h : turn *ᵥ Pi.single 2 1 = -Pi.single 1 1 := by
    rw [turn_apply]; funext i; fin_cases i <;> simp
  have e : Pi.single (3 : Ix) (1 : ℝ) = tx 0 (Pi.single 2 1) :=
    (tx_single_succ 1 (2 : Fin 3)).symm
  rw [← mulVec_single_one, e, turn4_tx, h, ← neg_zero (G := ℝ), tx_neg]
  exact congrArg Neg.neg (tx_single_succ 1 (1 : Fin 3))

/-- The quarter turn acts by -1 on the axial TT plane. -/
lemma TT.turn_axis_neg (ht : TT axis h) : action turn4 *ᵥ h = -h := by
  have ht' : TT axis (action turn4 *ᵥ h) := by
    have := tt_TT unit_axis_turn (action turn4 *ᵥ h)
    rw [mulVec_mulVec, turn4_tt, turn_axis, ← mulVec_mulVec, ht.tt_eq] at this
    exact this
  apply TT.axis_ext ht' ht.neg <;>
    rw [mat_action, map_neg, pull_apply, turn4_col2, Matrix.neg_apply]
  · rw [bil_single, ht.diag]
  · rw [turn4_col3, bil_neg_right, bil_single, (isSymm_mat h).apply]

/-! ## Gauge weights

Wick rotation `plus` along a (not necessarily normalized) timelike `Y`.
`A` sends a vector density to a covector.
`B` sends a metric increment to a contravariant symmetric two-tensor density,
in dual packing coordinates.
-/

def plus (g : H) (Y : V 4) : M :=
  mat g - (2 / bil (mat g) Y Y) • vecMulVec (mat g *ᵥ Y) (mat g *ᵥ Y)

def μ (g : H) : ℝ := √|(mat g).det|

def A (g : H) (Y : V 4) : M :=
  (μ g)⁻¹ • plus g Y

def B (g : H) (Y : V 4) : D :=
  μ g • (W * action ((plus g Y)⁻¹))

lemma plus_symm (g : H) (Y : V 4) : (plus g Y).IsSymm := by
  rw [Matrix.IsSymm, plus, transpose_sub, transpose_smul, transpose_vecMulVec, (isSymm_mat g).eq]

lemma A_symm (g : H) (Y : V 4) : (A g Y).IsSymm :=
  (plus_symm g Y).smul _

lemma B_symm (g : H) (Y : V 4) : (B g Y).IsSymm := by
  rw [Matrix.IsSymm, B, transpose_smul, transpose_mul, transpose_W,
    transpose_action_W, (plus_symm g Y).inv.eq]

variable {r : ℝ} {g : H} {Y : V 4}

lemma dualMat_B (g : H) (Y : V 4) (h : H) :
    dualMat (B g Y *ᵥ h) = μ g • pull (mat h) ((plus g Y)⁻¹) := by
  rw [B, smul_mulVec, ← mulVec_mulVec, map_smul, dualMat_W, mat_action]

lemma plus_smul (hr : r ≠ 0) (g : H) (Y : V 4) : plus g (r • Y) = plus g Y := by
  have e (t : ℝ) : 2 / (r ^ 2 * t) * r * r = 2 / t := by
    rw [mul_assoc, ← sq, mul_comm (r ^ 2) t, ← div_div,
      div_mul_cancel₀ _ (pow_ne_zero _ hr)]
  rw [plus, plus, mulVec_smul, smul_vecMulVec, vecMulVec_smul, bil_smul_smul,
    smul_smul, smul_smul, e]

lemma A_smul (hr : r ≠ 0) (g : H) (Y : V 4) : A g (r • Y) = A g Y := by
  rw [A, plus_smul hr]; rfl

lemma B_smul (hr : r ≠ 0) (g : H) (Y : V 4) : B g (r • Y) = B g Y := by
  rw [B, plus_smul hr]; rfl

lemma μ_action (S : M) (g : H) : μ (action S *ᵥ g) = |S.det| * μ g := by
  rw [μ, mat_action, det_pull, abs_mul, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, μ]

lemma plus_action (S : M) (g : H) (Y : V 4) :
    plus (action S *ᵥ g) Y = pull (plus g (S *ᵥ Y)) S := by
  rw [plus, mat_action, plus, bil_pull, pull_mulVec, sub_pull, smul_pull, pull_vecMulVec]

lemma A_action (S : M) (g : H) (Y : V 4) :
    A (action S *ᵥ g) Y = |S.det|⁻¹ • pull (A g (S *ᵥ Y)) S := by
  rw [A, A, plus_action, μ_action, smul_pull, smul_smul, mul_inv]

lemma B_action (S : M) (g : H) (Y : V 4) :
    B (action S *ᵥ g) Y = |S.det| • pull (B g (S *ᵥ Y)) (action S⁻¹) := by
  rw [B, B, plus_action, μ_action, smul_pull, smul_smul, inv_pull, pull,
    action_mul, action_mul, ← mul_assoc (action S⁻¹)ᵀ W, transpose_action_W]
  simp only [mul_assoc]

lemma action_scalar (r : ℝ) (g : H) :
    action (r • (1 : M)) *ᵥ g = r ^ 2 • g := by
  rw [action_smul, action_one, smul_mulVec, one_mulVec]

private lemma abs_det_scalar (r : ℝ) : |(r • (1 : M)).det| = (r ^ 2) ^ 2 := by
  rw [det_smul, det_one, mul_one, Fintype.card_fin, show 4 = 2*2 from rfl, pow_mul,
    abs_of_nonneg (sq_nonneg _)]

lemma inv_scalar (hr : r ≠ 0) : (r • (1 : M))⁻¹ = r⁻¹ • 1 :=
  inv_eq_left_inv (by rw [Matrix.smul_mul, one_mul, inv_smul_smul₀ hr])

lemma μ_scale (r : ℝ) (g : H) : μ (r ^ 2 • g) = r ^ 4 * μ g := by
  rw [← action_scalar, μ_action, abs_det_scalar, ← pow_mul]

lemma A_scale (hr : r ≠ 0) (g : H) (Y : V 4) :
    A (r ^ 2 • g) Y = (r ^ 2)⁻¹ • A g Y := by
  rw [← action_scalar, A_action, pull_smul, pull_one, smul_mulVec, one_mulVec,
    A_smul hr, smul_smul, abs_det_scalar, sq (r ^ 2), mul_inv,
    mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hr), mul_one]

lemma B_scale (hr : r ≠ 0) (g : H) (Y : V 4) :
    B (r ^ 2 • g) Y = B g Y := by
  rw [← action_scalar, B_action, inv_scalar hr, action_smul, action_one,
    pull_smul, pull_one, smul_mulVec, one_mulVec, B_smul hr, abs_det_scalar,
    inv_pow, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (pow_ne_zero _ hr))]

/-! ### Coframe normalization -/

def mink : H := ten (eta 4)

def bg (S : M) : H := action S *ᵥ mink

def vert (S : M) : V 4 := S⁻¹ *ᵥ e₀

lemma mat_mink : mat mink = eta 4 :=
  mat_ten_of_isSymm (lorentz_eta 4).isSymm

lemma μ_mink : μ mink = 1 := by
  rw [μ, mat_mink, det_eta, abs_neg, abs_one, Real.sqrt_one]

lemma bil_eta_time (v : V 4) : bil (eta 4) e₀ v = -v 0 := by
  rw [e₀, bil_eta (m := 3), tx_zero, sp_tx, zero_dotProduct, add_zero, one_mul]

lemma bil_mink_time : bil (mat mink) e₀ e₀ = -1 := by
  rw [mat_mink, bil_eta_time, e₀, tx_zero]

lemma plus_mink : plus mink e₀ = 1 := by
  apply bil_ext; intro v w
  have : v ⬝ᵥ w = v 0 * w 0 + sp v ⬝ᵥ sp w := by
    rw [← tx_dot (p := 3), tx_sp, tx_sp]
  rw [plus, bil_mink_time, mat_mink, sub_bil, smul_bil, bil_vecMulVec,
    ← bil_eq_dot (lorentz_eta 4).isSymm, bil_eta_time,
    ← bil_eq_dot (lorentz_eta 4).isSymm, bil_eta_time, bil_eta (m := 3), bil_one, this]
  ring

lemma A_mink : A mink e₀ = 1 := by
  rw [A, plus_mink, μ_mink, inv_one, one_smul]

lemma B_mink : B mink e₀ = W := by
  rw [B, plus_mink, μ_mink, one_smul, inv_one, action_one, mul_one]

variable {S : M}

lemma mat_bg (S : M) : mat (bg S) = pull (eta 4) S := by
  rw [bg, mat_action, mat_mink]

lemma lorentz_bg (hs : S.det ≠ 0) : Lorentz (mat (bg S)) := by
  rw [mat_bg]; exact (lorentz_eta 4).pull hs

lemma μ_bg (S : M) : μ (bg S) = |S.det| := by
  rw [bg, μ_action, μ_mink, mul_one]

lemma mul_vert (hs : S.det ≠ 0) : S *ᵥ vert S = e₀ :=
  mulVec_inv_mulVec₀ hs _

lemma bil_vert (hs : S.det ≠ 0) : bil (mat (bg S)) (vert S) (vert S) = -1 := by
  rw [bg, mat_action, bil_pull, mul_vert hs, bil_mink_time]

lemma plus_bg (hs : S.det ≠ 0) : plus (bg S) (vert S) = pull 1 S := by
  rw [bg, plus_action, mul_vert hs, plus_mink]

lemma A_bg (hs : S.det ≠ 0) :
    A (bg S) (vert S) = |S.det|⁻¹ • pull 1 S := by
  rw [A, plus_bg hs, μ_bg]

lemma B_bg (hs : S.det ≠ 0) :
    B (bg S) (vert S) = |S.det| • pull W (action S⁻¹) := by
  rw [bg, B_action, mul_vert hs, B_mink]

lemma exists_coframe (hg : Lorentz (mat g)) (hy : bil (mat g) Y Y < 0) :
    ∃ S r, S.det ≠ 0 ∧ 0 < (r : ℝ) ∧ g = bg S ∧ Y = r • vert S := by
  obtain ⟨T, ht, hy'⟩ := hg.exists_eta_unit (bil_timeUnit hy)
  have td := det_ne_of_pull_eta ht
  have hp : 0 < √(-bil (mat g) Y Y) := Real.sqrt_pos.mpr (neg_pos.mpr hy)
  refine ⟨T⁻¹, _, mat_inv_det_ne td, hp, ?_, ?_⟩
  · apply mat_injective
    rw [mat_bg, ← ht, pull_pull_inv _ td]
  · rw [vert, mat_inv_inv td, e₀_single, mulVec_single_one, hy', timeUnit,
      smul_inv_smul₀ hp.ne']

lemma plus_pos (hg : Lorentz (mat g)) (hy : bil (mat g) Y Y < 0) : (plus g Y).PosDef := by
  obtain ⟨S, r, hs, hr, rfl, rfl⟩ := exists_coframe hg hy
  rw [plus_smul hr.ne', plus_bg hs]
  exact PosDef.one.pull_of_det_ne hs

lemma μ_pos (hg : Lorentz (mat g)) : 0 < μ g :=
  Real.sqrt_pos.mpr (abs_pos.mpr hg.det_neg.ne)

lemma A_pos (hg : Lorentz (mat g)) (hy : bil (mat g) Y Y < 0) : (A g Y).PosDef :=
  (plus_pos hg hy).smul (inv_pos.mpr (μ_pos hg))

lemma B_pos (hg : Lorentz (mat g)) (hy : bil (mat g) Y Y < 0) : (B g Y).PosDef := by
  obtain ⟨S, r, hs, hr, rfl, rfl⟩ := exists_coframe hg hy
  rw [B_smul hr.ne', B_bg hs]
  exact (W_pos.pull_of_det_ne (action_det_ne (mat_inv_det_ne hs))).smul (abs_pos.mpr hs)

/-! ### Smoothness -/

variable {g : E → H} {Y : E → V 4}

lemma smooth_bg {S : E → M} (h : ContDiffWithinAt ℝ n S s x) :
    ContDiffWithinAt ℝ n (fun x => bg (S x)) s x :=
  (smooth_action h).matrix_mulVec contDiffWithinAt_const

lemma smooth_vert {S : E → M} (h : ContDiffWithinAt ℝ n S s x) (hs : (S x).det ≠ 0) :
    ContDiffWithinAt ℝ n (fun x => vert (S x)) s x :=
  (h.matrix_inv hs).matrix_mulVec contDiffWithinAt_const

lemma smooth_plus (hg : ContDiffWithinAt ℝ n g s x) (hy : ContDiffWithinAt ℝ n Y s x)
    (ht : bil (mat (g x)) (Y x) (Y x) < 0) :
    ContDiffWithinAt ℝ n (fun x => plus (g x) (Y x)) s x := by
  have m := mat.contDiff.comp_contDiffWithinAt hg
  exact m.sub ((contDiffWithinAt_const.div (m.bil hy hy) ht.ne).smul
    (smooth_vecMulVec (m.matrix_mulVec hy) (m.matrix_mulVec hy)))

lemma smooth_abs {f : E → ℝ} (hf : ContDiffWithinAt ℝ n f s x) (hx : f x ≠ 0) :
    ContDiffWithinAt ℝ n (fun x => |f x|) s x := by
  simp only [← Real.sqrt_sq_eq_abs]
  exact (hf.pow 2).sqrt (pow_ne_zero _ hx)

lemma smooth_μ (hg : ContDiffWithinAt ℝ n g s x) (hl : Lorentz (mat (g x))) :
    ContDiffWithinAt ℝ n (fun x => μ (g x)) s x :=
  (smooth_abs (mat.contDiff.comp_contDiffWithinAt hg).matrix_det hl.det_neg.ne).sqrt
    (abs_ne_zero.mpr hl.det_neg.ne)

lemma smooth_A (hg : ContDiffWithinAt ℝ n g s x) (hy : ContDiffWithinAt ℝ n Y s x)
    (hl : Lorentz (mat (g x))) (ht : bil (mat (g x)) (Y x) (Y x) < 0) :
    ContDiffWithinAt ℝ n (fun x => A (g x) (Y x)) s x :=
  ((smooth_μ hg hl).inv (μ_pos hl).ne').smul (smooth_plus hg hy ht)

lemma smooth_B (hg : ContDiffWithinAt ℝ n g s x) (hy : ContDiffWithinAt ℝ n Y s x)
    (hl : Lorentz (mat (g x))) (ht : bil (mat (g x)) (Y x) (Y x) < 0) :
    ContDiffWithinAt ℝ n (fun x => B (g x) (Y x)) s x :=
  (smooth_μ hg hl).smul (contDiffWithinAt_const.matrix_mul
    (smooth_action ((smooth_plus hg hy ht).matrix_inv (plus_pos hl ht).det_ne)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse
