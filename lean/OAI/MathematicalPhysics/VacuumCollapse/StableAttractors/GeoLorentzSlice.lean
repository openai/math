module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Temporal metrics and ADM algebra

General block-matrix splitting and Schur identity first. Temporality makes
the slice block positive definite. We identify the mixed block and Schur
complement from the unit normal and derive ADM decomposition, inverse,
determinant (by cofactor) and construction. Minkowski basis formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {n : ℕ} {g : Mat (n+1)}

open Mat hiding inv_inv

/-! ## Block splitting -/

lemma dtCov_dot (v : X (n+1)) : dtCov ⬝ᵥ v = v 0 := by
  simp [dtCov]

namespace Mat

lemma mv_zero_split (g : Mat (n+1)) (v : X (n+1)) :
    g.mv v 0 = g 0 0 * v 0 + X.tail (g 0) ⬝ᵥ X.tail v :=
  X.dot_tail (g 0) v

lemma mv_tail_split (g : Mat (n+1)) (v : X (n+1)) :
    X.tail (g.mv v) = v 0 • X.tail (g.tp 0) + g.slice.mv (X.tail v) := by
  funext i
  change g _ ⬝ᵥ v = v 0 * g i.succ 0 + _
  rw [X.dot_tail, mul_comm]
  rfl

lemma bil_slice (g : Mat (n+1)) (x y : X n) :
    g.bil (X.cons 0 x) (X.cons 0 y) = g.slice.bil x y := by
  rw [bil_eq_dot, X.dot_tail, mv_tail_split, X.tail_cons, X.tail_cons, X.cons_zero,
    X.cons_zero, zero_smul, zero_add, zero_mul, zero_add, bil_eq_dot]

lemma slice_symm (hg : g.Symm) : g.slice.Symm :=
  fun _ _ => hg _ _

lemma slice_pos_iff (hg : g.Symm) :
    g.slice.PosDef ↔ ∀ v ≠ 0, v 0 = 0 → 0 < g.bil v v := by
  constructor
  · intro hp v ne e
    rw [← X.cons_tail v, e, bil_slice]
    exact hp.pos _ fun he => ne (X.ext_tail e he)
  intro hp
  refine ⟨slice_symm hg, fun v ne => ?_⟩
  rw [← bil_slice]
  exact hp _ (fun he => ne (by simpa using congrArg X.tail he)) (X.cons_zero ..)

lemma bil_block {b : X n} (hr : g.slice.tp.mv b = X.tail (g 0))
    (hc : g.slice.mv b = X.tail (g.tp 0)) (v w : X (n+1)) :
    g.bil v w = (g 0 0 - g.slice.bil b b) * v 0 * w 0 +
      g.slice.bil (X.tail v + v 0 • b) (X.tail w + w 0 • b) := by
  rw [bil_eq_dot, X.dot_tail, mv_zero_split, mv_tail_split, ← hr, ← hc,
    dotProduct_comm (g.slice.tp.mv b), dot_tp_mv]
  simp only [bil_eq_dot, mv_add, mv_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma Symm.bil_block (hg : g.Symm) {b : X n} (hb : g.slice.mv b = X.tail (g 0))
    (v w : X (n+1)) :
    g.bil v w = (g 0 0 - g.slice.bil b b) * v 0 * w 0 +
      g.slice.bil (X.tail v + v 0 • b) (X.tail w + w 0 • b) :=
  Mat.bil_block (by rwa [(slice_symm hg).tp_eq]) (by rwa [hg.tp_eq]) v w

lemma inv_zero_eq_det_slice (g : Mat (n+1)) : g.inv 0 0 = g.det⁻¹ * g.slice.det := by
  change g.toMatrix⁻¹ 0 0 = _
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rfl

end Mat

/-! ## ADM of a temporal metric -/

namespace Temporal

lemma inv_zero_neg (h : Temporal g) : g.inv 0 0 < 0 := by
  rw [← bil_axis_axis g.inv]
  exact h.neg

lemma lapse_pos (h : Temporal g) : 0 < g.lapse :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr h.inv_zero_neg))

lemma inv_zero (h : Temporal g) : g.inv 0 0 = -(g.lapse ^ 2)⁻¹ := by
  rw [lapse, inv_pow, inv_inv, Real.sq_sqrt (neg_nonneg.mpr h.inv_zero_neg.le), neg_neg]

lemma slice_posDef (h : Temporal g) : g.slice.PosDef := by
  exact (slice_pos_iff h.isMetric.symm).mpr fun v ne e => h.pos ne ((dtCov_dot v).trans e)

lemma coord_pos (h : Temporal g) {v : X (n+1)} (hv : Future g dtCov v) (hne : v ≠ 0) :
    0 < v 0 := by
  rw [← dtCov_dot v]
  exact h.dot_pos hv hne

lemma normal_timelike (h : Temporal g) : Timelike g dtCov g.normal := by
  rw [normal, neg_smul, ← smul_neg]
  exact h.timelike_dual.smul h.lapse_pos

lemma mv_normal (h : Temporal g) : g.mv g.normal = -g.lapse • dtCov := by
  rw [normal, mv_smul, mv_inv_mv h.lorentz.det]

lemma bil_normal (h : Temporal g) (v : X (n+1)) :
    g.bil g.normal v = -g.lapse * v 0 := by
  rw [normal, bil_smul_left, h.isMetric.bil_inv_mv_left, dtCov_dot, smul_eq_mul]

lemma normal_zero (h : Temporal g) : g.normal 0 = g.lapse⁻¹ := by
  change (-g.lapse • g.inv.mv (axis _ 0)) 0 = _
  rw [Pi.smul_apply, mv_axis_apply, h.inv_zero, smul_eq_mul]
  field_simp [h.lapse_pos.ne']

lemma normal_unit (h : Temporal g) : g.bil g.normal g.normal = -1 := by
  rw [h.bil_normal, h.normal_zero, neg_mul, mul_inv_cancel₀ h.lapse_pos.ne']

lemma inv_zero_succ (h : Temporal g) (i : Fin n) :
    g.inv 0 i.succ = (g.lapse ^ 2)⁻¹ * g.shift i := by
  unfold shift
  rw [h.inv_zero]
  field_simp [h.lapse_pos.ne']

lemma normal_tail (h : Temporal g) : X.tail g.normal = -g.lapse⁻¹ • g.shift := by
  funext i
  change (-g.lapse • g.inv.mv (axis _ 0)) i.succ = -g.lapse⁻¹ * g.shift i
  rw [Pi.smul_apply, mv_axis_apply, h.isMetric.symm.inv i.succ, h.inv_zero_succ, smul_eq_mul]
  field_simp [h.lapse_pos.ne']

private lemma mv_shift (h : Temporal g) :
    g.mv (X.cons 1 (-g.shift)) = -(g.lapse ^ 2) • dtCov := by
  have e : g.lapse • g.normal = X.cons 1 (-g.shift) := by
    apply X.ext_tail
    · rw [Pi.smul_apply, X.cons_zero, h.normal_zero, smul_eq_mul,
        mul_inv_cancel₀ h.lapse_pos.ne']
    rw [X.tail_cons, X.tail_smul, h.normal_tail, smul_smul, mul_neg,
      mul_inv_cancel₀ h.lapse_pos.ne', neg_one_smul]
  rw [← e, mv_smul, h.mv_normal, smul_smul, mul_neg, sq]

lemma shift_lower (h : Temporal g) : g.slice.mv g.shift = X.tail (g 0) := by
  have t : X.tail (dtCov : X (n+1)) = 0 := by
    funext i
    simp [X.tail, dtCov]
  have e := congrArg X.tail (mv_shift h)
  rwa [mv_tail_split, h.isMetric.symm.tp_eq, X.tail_cons, X.cons_zero, one_smul,
    mv_neg, X.tail_smul, t, smul_zero, ← sub_eq_add_neg, sub_eq_zero, eq_comm] at e

lemma shift_eq (h : Temporal g) : g.shift = g.slice.inv.mv (X.tail (g 0)) := by
  rw [← h.shift_lower, inv_mv_mv h.slice_posDef.det]

private lemma schur (h : Temporal g) :
    g 0 0 - g.slice.bil g.shift g.shift = -(g.lapse ^ 2) := by
  have e := congrFun (mv_shift h) 0
  rwa [mv_zero_split, X.cons_zero, mul_one, X.tail_cons, ← h.shift_lower,
    dotProduct_neg, dotProduct_comm, ← bil_eq_dot, ← sub_eq_add_neg,
    Pi.smul_apply, dtCov, Pi.single_eq_same, smul_eq_mul, mul_one] at e

lemma bil (h : Temporal g) (v w : X (n+1)) :
    g.bil v w = -(g.lapse ^ 2) * v 0 * w 0 +
      g.slice.bil (X.tail v + v 0 • g.shift) (X.tail w + w 0 • g.shift) := by
  rw [h.isMetric.symm.bil_block h.shift_lower, schur h]

lemma mv_tail (h : Temporal g) (v : X (n+1)) :
    X.tail (g.mv v) = g.slice.mv (X.tail v + v 0 • g.shift) := by
  rw [mv_tail_split, h.isMetric.symm.tp_eq, mv_add, mv_smul, h.shift_lower, add_comm]

lemma inv_mv_zero (h : Temporal g) (p : X (n+1)) :
    g.inv.mv p 0 = -(g.lapse ^ 2)⁻¹ * (p 0 - g.shift ⬝ᵥ X.tail p) := by
  have e : X.tail (g.inv 0) = (g.lapse ^ 2)⁻¹ • g.shift :=
    funext fun i => h.inv_zero_succ i
  rw [mv_zero_split, h.inv_zero, e, smul_dotProduct, smul_eq_mul, mul_sub, neg_mul,
    neg_mul, sub_neg_eq_add]

lemma inv_mv_tail (h : Temporal g) (p : X (n+1)) :
    X.tail (g.inv.mv p) = g.slice.inv.mv (X.tail p) - g.inv.mv p 0 • g.shift := by
  apply mv_injective h.slice_posDef.det
  rw [mv_sub, mv_inv_mv h.slice_posDef.det, eq_sub_iff_add_eq,
    ← mv_add, ← h.mv_tail, mv_inv_mv h.lorentz.det]

lemma inv_bil (h : Temporal g) (p q : X (n+1)) :
    g.inv.bil p q = -(g.lapse ^ 2)⁻¹ * (p 0 - g.shift ⬝ᵥ X.tail p) *
      (q 0 - g.shift ⬝ᵥ X.tail q) + g.slice.inv.bil (X.tail p) (X.tail q) := by
  rw [bil_eq_dot, X.dot_tail, h.inv_mv_tail, dotProduct_sub, dotProduct_smul,
    dotProduct_comm _ g.shift, ← bil_eq_dot, h.inv_mv_zero, smul_eq_mul]
  ring

lemma inv_succ_succ (h : Temporal g) (i j : Fin n) :
    g.inv i.succ j.succ = g.slice.inv i j - (g.lapse ^ 2)⁻¹ * g.shift i * g.shift j := by
  have t : X.tail (axis _ j.succ) = axis (X n) j := by
    funext k
    change (Pi.single j.succ 1 : X _) k.succ = (Pi.single j 1 : X _) k
    simp [Pi.single_apply]
  have e := congrFun (h.inv_mv_tail (axis _ j.succ)) i
  rwa [X.tail_apply, mv_axis_apply, mv_axis_apply, h.inv_zero_succ, t, Pi.sub_apply,
    mv_axis_apply, Pi.smul_apply, smul_eq_mul, mul_right_comm] at e

lemma det_eq (h : Temporal g) : g.det = -(g.lapse ^ 2) * g.slice.det := by
  have e := g.inv_zero_eq_det_slice
  have ne : -(g.lapse ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ h.lapse_pos.ne')
  rwa [h.inv_zero, eq_inv_mul_iff_mul_eq₀ h.lorentz.det, mul_comm, ← inv_neg,
    inv_mul_eq_iff_eq_mul₀ ne] at e

end Temporal

lemma IsLorentz.temporal (h : IsLorentz g) (hp : g.slice.PosDef) : Temporal g := by
  apply h.oriented_of_pos
  simp only [dtCov_dot]
  exact (slice_pos_iff h.symm).mp hp

/-! ## Metric scaling and construction -/

namespace Mat

variable {c N : ℝ} {h : Mat n}

lemma slice_smul (c : ℝ) (g : Mat (n+1)) : (c • g).slice = c • g.slice := rfl

lemma lapse_smul (hc : 0 < c) (g : Mat (n+1)) : (c • g).lapse = Real.sqrt c * g.lapse := by
  unfold lapse
  rw [inv_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_neg,
    Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_inv, mul_inv, _root_.inv_inv]

lemma shift_smul (hc : c ≠ 0) (g : Mat (n+1)) : (c • g).shift = g.shift := by
  funext i
  simp only [shift, inv_smul, Pi.smul_apply, smul_eq_mul, ← mul_neg,
    mul_div_mul_left _ _ (inv_ne_zero hc)]

lemma normal_smul (hc : 0 < c) (g : Mat (n+1)) :
    (c • g).normal = (Real.sqrt c)⁻¹ • g.normal := by
  have e : Real.sqrt c * c⁻¹ = (Real.sqrt c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← mul_assoc, ← sq, Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne']
  unfold normal
  rw [lapse_smul hc, inv_smul, smul_mv, smul_smul, neg_mul, mul_right_comm _ g.lapse, e,
    smul_smul, mul_neg]

lemma slice_adm (N : ℝ) (β : X n) (h : Mat n) : (adm N β h).slice = h := by
  funext i j
  simp [slice, adm]

private lemma row (N : ℝ) (β : X n) (h : Mat n) :
    X.tail (adm N β h 0) = h.tp.mv β := by simp [adm]

lemma bil_adm (N : ℝ) (β : X n) (h : Mat n) (v w : X (n+1)) :
    (adm N β h).bil v w = -(N ^ 2) * v 0 * w 0 +
      h.bil (X.tail v + v 0 • β) (X.tail w + w 0 • β) := by
  rw [bil_block (b := β) _ _, slice_adm]
  · simp [adm]
  · rw [slice_adm, row]
  · rw [slice_adm]
    funext i
    simp [X.tail, adm]

lemma temporal_adm (hN : 0 < N) (β : X n) (hp : h.PosDef) : Temporal (adm N β h) := by
  have sym : (adm N β h).Symm := Symm.of_bil fun v w => by
    rw [bil_adm, bil_adm, mul_right_comm _ (v 0), hp.symm.bil]
  have sl : (adm N β h).slice.PosDef := by rwa [slice_adm]
  have sq : -(N^2) < 0 := neg_neg_of_pos (pow_pos hN _)
  have e (v : X (n+1)) : (adm N β h).bil (X.cons 1 (-β)) v = -(N^2) * v 0 := by
    simp [bil_adm]
  refine IsLorentz.temporal ⟨sym, X.cons 1 (-β), ?_, ?_⟩ sl
  · rwa [e, X.cons_zero, mul_one]
  intro v ne orth
  rw [e] at orth
  exact (slice_pos_iff sym).mp sl _ ne ((mul_eq_zero.mp orth).resolve_left sq.ne)

lemma shift_adm (hN : 0 < N) (β : X n) (hp : h.PosDef) : (adm N β h).shift = β := by
  rw [(temporal_adm hN β hp).shift_eq, row, slice_adm, hp.symm.tp_eq, inv_mv_mv hp.det]

lemma lapse_adm (hN : 0 < N) (β : X n) (hp : h.PosDef) : (adm N β h).lapse = N := by
  have ht := temporal_adm hN β hp
  apply (sq_eq_sq₀ ht.lapse_pos.le hN.le).mp
  rw [← neg_inj, ← Temporal.schur ht, shift_adm hN β hp, slice_adm]
  simp [adm]

end Mat

lemma Temporal.adm_eq (h : Temporal g) : Mat.adm g.lapse g.shift g.slice = g :=
  ext_bil fun x y => (bil_adm ..).trans (h.bil x y).symm

/-! ## Minkowski -/

lemma mink_eq_adm (n : ℕ) : mink n = Mat.adm 1 0 (Mat.one n) := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [mink, adm, Mat.one_apply, Ne.symm (Fin.succ_ne_zero _)]

lemma temporal_mink (n : ℕ) : Temporal (mink n) := by
  rw [mink_eq_adm]
  exact temporal_adm one_pos _ PosDef.one

lemma mink_det (n : ℕ) : (mink n).det = -1 := by
  rw [(temporal_mink _).det_eq, mink_eq_adm, slice_adm, det_one,
    lapse_adm one_pos _ PosDef.one, one_pow, mul_one]

lemma mink_bil (v w : X (n+1)) :
    (mink n).bil v w = -(v 0 * w 0) + X.tail v ⬝ᵥ X.tail w := by
  simp [mink_eq_adm, bil_adm]

lemma mink_mv (v : X (n+1)) :
    (mink n).mv v = X.cons (-v 0) (X.tail v) := by
  funext i
  rw [mv_apply]
  cases i using Fin.cases <;> simp [mink, ite_mul, X.tail]

lemma mink_inv (n : ℕ) : (mink n).inv = mink n := by
  apply inv_eq_left_inv
  apply ext_mv
  intro v
  simp [mm_mv, mink_mv]

lemma mink_future (v : X (n+1)) :
    Future (mink n) dtCov v ↔ len (X.tail v) ≤ v 0 := by
  rw [Future, dtCov_dot, mink_bil, ← len_sq_dot, ← sq, add_comm, ← sub_eq_add_neg]
  constructor
  · rintro ⟨e, p⟩
    apply (sq_le_sq₀ (len_nonneg _) p).mp
    exact sub_nonpos.mp e
  intro le
  exact ⟨sub_nonpos.mpr (pow_le_pow_left₀ (len_nonneg _) le _), (len_nonneg _).trans le⟩

lemma mink_timelike (v : X (n+1)) :
    Timelike (mink n) dtCov v ↔ len (X.tail v) < v 0 := by
  rw [Timelike, dtCov_dot, mink_bil, ← len_sq_dot, ← sq, add_comm, ← sub_eq_add_neg]
  constructor
  · rintro ⟨e, p⟩
    apply (sq_lt_sq₀ (len_nonneg _) p.le).mp
    exact sub_neg.mp e
  intro lt
  have p := (len_nonneg _).trans_lt lt
  exact ⟨sub_neg.mpr ((sq_lt_sq₀ (len_nonneg _) p.le).mpr lt), p⟩

/-! ## Pullbacks preserving time -/

lemma Mat.tp_mv_dtCov {m : ℕ} (A : Mat (n+1) m) : A.tp.mv dtCov = A 0 :=
  funext (A.tp.mv_axis_apply 0)

variable {A : Mat (n+1)}

lemma Mat.one_time_row : one (n+1) 0 = dtCov := by
  rw [← tp_mv_dtCov (one _), tp_one, one_mv]

lemma Mat.inv_time_row (hA : A.det ≠ 0) : A.inv 0 = dtCov ↔ A 0 = dtCov := by
  have h : A.tp.det ≠ 0 := by rwa [det_tp]
  rw [← tp_mv_dtCov A.inv, tp_inv, ← (mv_injective h).eq_iff, mv_inv_mv h, tp_mv_dtCov, eq_comm]

lemma Temporal.pull_time (h : Temporal g) (hA : A.det ≠ 0) (ht : A 0 = dtCov) :
    Temporal (g.pull A) := by
  simpa only [tp_mv_dtCov, ht] using h.pull hA

lemma Mat.inv_zero_pull_time (g : Mat (n+1)) (hA : A.det ≠ 0) (ht : A 0 = dtCov) :
    (g.pull A).inv 0 0 = g.inv 0 0 := by
  have d := inv_pull_bil g hA dtCov dtCov
  rw [tp_mv_dtCov, ht] at d
  simpa only [show dtCov = axis (X (n+1)) 0 from rfl, bil_axis_axis] using d

lemma Mat.lapse_pull_time (g : Mat (n+1)) (hA : A.det ≠ 0) (ht : A 0 = dtCov) :
    (g.pull A).lapse = g.lapse := by
  rw [Mat.lapse, inv_zero_pull_time g hA ht, Mat.lapse]

open Filter Topology

lemma jac_time_row {φ : X (n+1) → X (n+1)} {x : X (n+1)}
    (h : DifferentiableAt ℝ φ x) (ht : ∀ᶠ y in 𝓝 x, φ y 0 = y 0) :
    jac φ x 0 = dtCov := by
  let π : X (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have q := π.hasFDerivAt.comp x differentiableAt_id.hasFDerivAt
  have d := (π.hasFDerivAt.comp x h.hasFDerivAt).unique (q.congr_of_eventuallyEq ht)
  rw [← one_time_row, ← jac_id x]
  ext i
  exact DFunLike.congr_fun d (axis (X (n+1)) i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
