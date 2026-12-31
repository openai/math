module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Lower triangular coframes

Factor a positive definite matrix recursively by splitting off its first
coordinate, using the same block formulas as ADM. The positive Schur pivot
yields a smooth, scale-equivariant choice. Temporal metric case: use Cholesky
on the slice block and augment using lapse and shift.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

variable {n : ℕ}

namespace Mat

/-! ## Prepending a coordinate -/

lemma prepend_det (a : ℝ) (b : X n) (B : Mat n) :
    (prepend a b B).det = a * B.det := by
  have e : (prepend a b B).toMatrix.submatrix Fin.succ Fin.succ = B.toMatrix := by
    ext; simp [prepend]
  rw [det, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, e]
  simp [prepend, det]

lemma prepend_mv (a : ℝ) (b : X n) (B : Mat n) (v : X (n+1)) :
    (prepend a b B).mv v = X.cons (a * v 0) (B.mv (X.tail v + v 0 • b)) := by
  funext i
  rw [mv_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero => simp [prepend]
  | succ i =>
    simp only [prepend, Fin.cons_succ, X.cons_zero, X.cons_succ, mv_add, mv_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, add_comm]
    rfl

private lemma prepend_lower {B : Mat n} (hB : ∀ i j, i < j → B i j = 0) (a : ℝ) (b : X n)
    {i j : Fin (n+1)} (h : i < j) : prepend a b B i j = 0 := by
  cases j using Fin.cases with
  | zero => exact False.elim (h.not_ge (Fin.zero_le _))
  | succ j =>
    cases i using Fin.cases with
    | zero => simp [prepend]
    | succ i => simp [prepend, hB _ _ (Fin.succ_lt_succ_iff.mp h)]

private lemma prepend_smul (a : ℝ) (b : X n) (B : Mat n) (c : ℝ) :
    prepend (c * a) b (c • B) = c • prepend a b B := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [prepend]

lemma prepend_one : prepend 1 0 (one n) = one (n+1) := by
  apply ext_mv
  intro v
  simp [prepend_mv]

lemma prepend_reg {k : ℕ∞} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {a : E → ℝ} {b : E → X n} {B : E → Mat n}
    (ha : CAt k a x) (hb : CAt k b x) (hB : CAt k B x) :
    CAt k (fun y => prepend (a y) (b y) (B y)) x := by
  apply CAt.mat_iff.mpr
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [prepend, Fin.cons_zero, Fin.cons_succ, X.cons_zero, X.cons_succ]
  · exact ha
  · exact contDiffAt_const
  · exact contDiffAt_pi.mp (hB.mv hb) _
  · exact hB.entry _ _

/-! ## Cholesky -/

lemma chol_lower (g : Mat n) {i j : Fin n} (h : i < j) : g.chol i j = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [chol]
    exact prepend_lower (fun _ _ => ih _) _ _ h

private def slope (g : Mat (n+1)) := g.slice.inv.mv (X.tail (g 0))

private def pivot (g : Mat (n+1)) := g 0 0 - g.slice.bil (slope g) (slope g)

private lemma chol_succ (g : Mat (n+1)) :
    g.chol = prepend (Real.sqrt (pivot g)) (slope g) g.slice.chol := by
  rw [chol]
  rfl

private lemma sub_posDef {g : Mat (n+1)} (h : g.PosDef) : g.slice.PosDef :=
  (slice_pos_iff h.symm).mpr fun _ ne _ => h.pos _ ne

private lemma slope_lower {g : Mat (n+1)} (h : g.PosDef) :
    g.slice.mv (slope g) = X.tail (g 0) :=
  mv_inv_mv (sub_posDef h).det _

private lemma pivot_pos {g : Mat (n+1)} (h : g.PosDef) : 0 < pivot g := by
  have p := h.pos (X.cons 1 (-slope g)) (fun e => by simpa using congrFun e 0)
  rw [h.symm.bil_block (slope_lower h)] at p
  simpa only [pivot, X.cons_zero, X.tail_cons, one_smul, neg_add_cancel, bil_zero_left,
    mul_one, add_zero] using p

private lemma reg_slope {g : Mat (n+1)} (h : g.slice.det ≠ 0) :
    CAt ⊤ slope g := by
  have hi : CAt ⊤ id g := contDiffAt_id
  exact ((slice_reg g).matInv h).mv (contDiffAt_pi.mpr fun i => hi.entry 0 i.succ)

private lemma reg_pivot {g : Mat (n+1)} (h : g.slice.det ≠ 0) :
    CAt ⊤ pivot g := by
  have hi : CAt ⊤ id g := contDiffAt_id
  exact (hi.entry 0 0).sub ((slice_reg g).bil (reg_slope h) (reg_slope h))

namespace PosDef

variable {g : Mat n} {c : ℝ}

lemma det_chol_pos (h : g.PosDef) : 0 < g.chol.det := by
  induction n with
  | zero => rw [chol, det_one]; exact one_pos
  | succ n ih =>
    rw [chol_succ, prepend_det]
    exact mul_pos (Real.sqrt_pos.mpr (pivot_pos h)) (ih (sub_posDef h))

lemma chol_diag_pos (h : g.PosDef) (i : Fin n) : 0 < g.chol i i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [chol_succ, prepend]
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero, X.cons_zero]; exact Real.sqrt_pos.mpr (pivot_pos h)
    | succ i => rw [Fin.cons_succ, X.cons_succ]; exact ih (sub_posDef h) i

lemma pull_chol (h : g.PosDef) : (Mat.one n).pull g.chol = g := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have sl := ih (sub_posDef h)
    apply ext_bil
    intro v w
    rw [pull_bil, one_bil, chol_succ, prepend_mv, prepend_mv, X.dot_cons,
      ← one_bil, ← pull_bil, sl, h.symm.bil_block (slope_lower h),
      mul_mul_mul_comm _ (v 0), ← sq, Real.sq_sqrt (pivot_pos h).le, ← mul_assoc]
    rfl

lemma chol_transpose (h : g.PosDef) : g.chol.tp.mm g.chol = g := by
  simpa [Mat.pull] using h.pull_chol

lemma pull_chol_inv (h : g.PosDef) : g.pull g.chol.inv = Mat.one n := by
  exact (congrArg (fun x => x.pull g.chol.inv) h.pull_chol.symm).trans
    (pull_inv_cancel _ h.det_chol_pos.ne')

open Filter Topology

lemma eventually_chol_reg (h : g.PosDef) : ∀ᶠ x in 𝓝 g, CAt ⊤ Mat.chol x := by
  induction n with
  | zero =>
    rw [show (Mat.chol : Mat 0 → _) = fun _ => Mat.one 0 by funext; rw [chol]]
    exact Eventually.of_forall fun _ => contDiffAt_const
  | succ n ih =>
    have sl := sub_posDef h
    filter_upwards [(reg_pivot sl.det).continuousAt.eventually_ne (pivot_pos h).ne',
      ((slice_reg g).det.continuousAt.eventually_ne sl.det),
      (slice_reg g).continuousAt.eventually (ih sl)] with x p d e
    rw [funext (chol_succ (n := n))]
    exact prepend_reg ((reg_pivot d).sqrt p) (reg_slope d) (e.comp x (slice_reg x))

lemma chol_reg (h : g.PosDef) : CAt ⊤ Mat.chol g := h.eventually_chol_reg.self_of_nhds

lemma chol_smul (h : g.PosDef) (hc : 0 < c) :
    (c • g).chol = Real.sqrt c • g.chol := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have s : slope (c • g) = slope g := by
      unfold slope
      rw [slice_smul, inv_smul, Pi.smul_apply, X.tail_smul, smul_mv, mv_smul,
        smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have p : pivot (c • g) = c * pivot g := by
      unfold pivot
      rw [slice_smul, s, smul_bil, mul_sub]
      rfl
    rw [chol_succ, chol_succ g, p, Real.sqrt_mul hc.le, s, slice_smul,
      ih (sub_posDef h), prepend_smul]

end PosDef

lemma chol_one (n : ℕ) : (Mat.one n).chol = Mat.one n := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have s : slope (one (n+1)) = 0 := by
      have : X.tail (one (n+1) 0) = 0 := by
        funext i
        rw [X.tail_apply, one_apply, ite_eq_right (Fin.succ_ne_zero i).symm]
        rfl
      rw [slope, this, mv_zero]
    have sl : (one (n+1)).slice = one n := by funext; simp [slice, one_apply]
    rw [chol_succ]
    simp [pivot, s, sl, one_apply, ih, prepend_one]

/-! ## Lorentzian coframe -/

lemma coframe_lower (g : Mat (n+1)) {i j : Fin (n+1)} (h : i < j) :
    g.coframe i j = 0 := by
  exact prepend_lower (fun _ _ => chol_lower _) _ _ h

lemma coframe_zero (g : Mat (n+1)) : g.coframe 0 = g.lapse • dtCov := by
  funext i
  cases i using Fin.cases <;> simp [coframe, prepend, dtCov]

lemma coframe_mink (n : ℕ) : (mink n).coframe = Mat.one (n+1) := by
  rw [coframe, mink_eq_adm, lapse_adm one_pos _ PosDef.one, shift_adm one_pos _ PosDef.one,
    slice_adm, chol_one, prepend_one]

end Mat

namespace Temporal

open Mat

variable {g : Mat (n+1)} {c : ℝ}

lemma det_coframe_pos (h : Temporal g) : 0 < g.coframe.det := by
  rw [coframe, prepend_det]
  exact mul_pos h.lapse_pos h.slice_posDef.det_chol_pos

lemma coframe_diag_pos (h : Temporal g) (i : Fin (n+1)) : 0 < g.coframe i i := by
  rw [coframe, prepend]
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero, X.cons_zero]; exact h.lapse_pos
  | succ i => rw [Fin.cons_succ, X.cons_succ]; exact h.slice_posDef.chol_diag_pos i

lemma pull_coframe (h : Temporal g) : (mink n).pull g.coframe = g := by
  apply ext_bil
  intro v w
  rw [pull_bil, coframe, prepend_mv, prepend_mv, mink_bil, X.cons_zero, X.cons_zero,
    X.tail_cons, X.tail_cons, ← one_bil, ← pull_bil, h.slice_posDef.pull_chol, h.bil,
    mul_mul_mul_comm _ (v 0), ← sq, ← neg_mul, ← mul_assoc]

lemma pull_coframe_inv (h : Temporal g) : g.pull g.coframe.inv = mink n := by
  exact (congrArg (fun x => x.pull g.coframe.inv) h.pull_coframe.symm).trans
    (pull_inv_cancel _ h.det_coframe_pos.ne')

lemma coframe_normal (h : Temporal g) : g.coframe.mv g.normal = dtCov := by
  rw [coframe, prepend_mv, h.normal_zero, h.normal_tail, neg_smul, neg_add_cancel,
    mv_zero, mul_inv_cancel₀ h.lapse_pos.ne']
  funext i
  cases i using Fin.cases <;> simp [dtCov]

lemma coframe_future (h : Temporal g) (v : X (n+1)) :
    Future (mink n) dtCov (g.coframe.mv v) ↔ Future g dtCov v := by
  unfold Future
  rw [← pull_bil, h.pull_coframe, dtCov_dot, dtCov_dot, coframe, prepend_mv,
    X.cons_zero, mul_nonneg_iff_of_pos_left h.lapse_pos]

lemma coframe_reg (h : Temporal g) : CAt ⊤ Mat.coframe g := by
  exact prepend_reg h.lapse_reg h.shift_reg (h.slice_posDef.chol_reg.comp g (slice_reg g))

lemma coframe_smul (h : Temporal g) (hc : 0 < c) :
    (c • g).coframe = Real.sqrt c • g.coframe := by
  unfold coframe
  rw [lapse_smul hc, shift_smul hc.ne', slice_smul, h.slice_posDef.chol_smul hc, prepend_smul]

end Temporal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
