module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Section root algebra

The signed Hamiltonian in the chosen time slicing is the negative of the
time component of the null covector, at fixed spatial covector.
Here are its elementary properties, regularity, and variation formula.

* `RootOpen` gives open hypotheses (part of `RootReg`) for positivity and
  smoothness at nonzero momentum.
* `RootReg.factor` and `RootReg.null_iff` identify the two null roots.
* `RootReg.fderiv_signed` gives dependence on the metric and spatial covector,
  in particular `readReal` for the negative metric variation (ADS xray).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith TangentTactic

open _root_.Set _root_.Filter Matrix
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

lemma dot_vecT (a : ℝ) (ξ : V 3) (v : V 4) :
    vecT a ξ ⬝ᵥ v = a * v 0 + ξ ⬝ᵥ space v := by
  rw [dotProduct, Fin.sum_univ_succ, vecT_zero]
  simp only [vecT_succ]
  rfl

lemma vecT_add (a b : ℝ) (ξ η : V 3) :
    vecT (a + b) (ξ + η) = vecT a ξ + vecT b η := by
  funext i
  fin_cases i <;> rfl

lemma vecT_smul (c a : ℝ) (ξ : V 3) :
    vecT (c * a) (c • ξ) = c • vecT a ξ := by
  funext i
  fin_cases i <;> rfl

lemma vecT_smul_zero (c : ℝ) (ξ : V 3) : vecT 0 (c • ξ) = c • vecT 0 ξ := by
  rw [← vecT_smul, mul_zero]

lemma vecT_neg (a : ℝ) (ξ : V 3) : vecT (-a) (-ξ) = -vecT a ξ := by
  funext i
  fin_cases i <;> rfl

lemma vecT_neg_zero (ξ : V 3) : vecT 0 (-ξ) = -vecT 0 ξ := by
  rw [← vecT_neg, neg_zero]

lemma vecT_zero_zero : vecT 0 (0 : V 3) = 0 := by
  funext i; fin_cases i <;> rfl

lemma swap_pair {A : Mat 4 4} (h : Aᵀ = A) (x y : V 4) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

lemma val_sq (s : Sense) : s.val ^ 2 = 1 := by rw [← sq_abs, Sense.abs_val, one_pow]

lemma val_ne (s : Sense) : s.val ≠ 0 :=
  abs_ne_zero.mp (by rw [Sense.abs_val]; exact one_ne_zero)

variable {G : Mat 4 4} {ξ : V 3}

lemma RootReg.inv_symm (h : RootReg G) : G⁻¹ᵀ = G⁻¹ := by
  rw [transpose_nonsing_inv, h.symm]

/-- Dual null vector before normalizing its time component. -/
def rootVec (G : Mat 4 4) (s : Sense) (ξ : V 3) : V 4 :=
  G⁻¹ *ᵥ rootCov G s ξ

lemma rootRay_eq (G : Mat 4 4) (s : Sense) (ξ : V 3) :
    rootRay G s ξ = (rootVec G s ξ 0)⁻¹ • rootVec G s ξ := rfl

lemma space_rootCov (G : Mat 4 4) (s : Sense) (ξ : V 3) :
    space (rootCov G s ξ) = ξ := space_vecT ..

private def B (G : Mat 4 4) (ξ : V 3) : ℝ := (G⁻¹ *ᵥ vecT 0 ξ) 0
private def C (G : Mat 4 4) (ξ : V 3) : ℝ := vecT 0 ξ ⬝ᵥ (G⁻¹ *ᵥ vecT 0 ξ)

/-- Discriminant (in the convention with cross term twice the off-diagonal). -/
def disc (G : Mat 4 4) (ξ : V 3) : ℝ :=
  ((G⁻¹ *ᵥ vecT 0 ξ) 0) ^ 2 - G⁻¹ 0 0 * (vecT 0 ξ ⬝ᵥ (G⁻¹ *ᵥ vecT 0 ξ))

private lemma disc_eq : disc G ξ = B G ξ ^ 2 - G⁻¹ 0 0 * C G ξ := rfl

private lemma hroot_eq (s : Sense) :
    hroot G s ξ = (Real.sqrt (disc G ξ) - s.val * B G ξ) / (-G⁻¹ 0 0) := rfl

section Scale

lemma disc_smul (G : Mat 4 4) (a : ℝ) (ξ : V 3) : disc G (a • ξ) = a ^ 2 * disc G ξ := by
  rw [disc, disc, vecT_smul_zero, mulVec_smul, smul_dotProduct, dotProduct_smul,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rarith

lemma hroot_smul (G : Mat 4 4) (s : Sense) {a : ℝ} (ha : 0 ≤ a) (ξ : V 3) :
    hroot G s (a • ξ) = a * hroot G s ξ := by
  rw [hroot_eq, hroot_eq, disc_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha,
    B, vecT_smul_zero, mulVec_smul, Pi.smul_apply, smul_eq_mul, B]
  rarith

lemma hroot_zero (G : Mat 4 4) (s : Sense) : hroot G s 0 = 0 := by
  simpa only [zero_smul, zero_mul] using hroot_smul G s (le_refl 0) 0

lemma rootCov_smul (G : Mat 4 4) (s : Sense) {a : ℝ} (ha : 0 ≤ a) (ξ : V 3) :
    rootCov G s (a • ξ) = a • rootCov G s ξ := by
  rw [rootCov, rootCov, ← vecT_smul, hroot_smul _ _ ha, mul_left_comm, neg_mul_eq_mul_neg]

lemma rootVec_smul (G : Mat 4 4) (s : Sense) {a : ℝ} (ha : 0 ≤ a) (ξ : V 3) :
    rootVec G s (a • ξ) = a • rootVec G s ξ := by
  rw [rootVec, rootCov_smul _ _ ha, mulVec_smul, rootVec]

lemma rootRay_smul (G : Mat 4 4) (s : Sense) {a : ℝ} (ha : 0 < a) (ξ : V 3) :
    rootRay G s (a • ξ) = rootRay G s ξ := by
  rw [rootRay_eq, rootVec_smul _ _ ha.le, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev,
    smul_smul, inv_mul_cancel_right₀ ha.ne', ← rootRay_eq]

lemma hroot_neg (G : Mat 4 4) (s : Sense) (ξ : V 3) : hroot G (-s) (-ξ) = hroot G s ξ := by
  simp only [hroot, Sense.val_neg, vecT_neg_zero, mulVec_neg, Pi.neg_apply,
    neg_dotProduct, dotProduct_neg, neg_neg, neg_sq, neg_mul_neg]

lemma rootCov_neg (G : Mat 4 4) (s : Sense) (ξ : V 3) :
    rootCov G (-s) (-ξ) = -rootCov G s ξ := by
  rw [rootCov, rootCov, hroot_neg, Sense.val_neg, neg_mul, vecT_neg]

lemma rootVec_neg (G : Mat 4 4) (s : Sense) (ξ : V 3) :
    rootVec G (-s) (-ξ) = -rootVec G s ξ := by
  rw [rootVec, rootCov_neg, mulVec_neg, rootVec]

lemma rootRay_neg (G : Mat 4 4) (s : Sense) (ξ : V 3) :
    rootRay G (-s) (-ξ) = rootRay G s ξ := by
  rw [rootRay_eq, rootVec_neg, Pi.neg_apply, inv_neg, neg_smul_neg, ← rootRay_eq]

end Scale

private lemma vecT_split (t : ℝ) (ξ : V 3) :
    vecT t ξ = Pi.single 0 t + vecT 0 ξ := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Pi.add_apply, Pi.single_eq_same, vecT_zero, vecT_zero, add_zero]
  | succ i =>
    rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), vecT_succ, vecT_succ, zero_add]

private lemma time_eq (t : ℝ) :
    (G⁻¹ *ᵥ vecT t ξ) 0 = G⁻¹ 0 0 * t + B G ξ := by
  rw [vecT_split, mulVec_add, Pi.add_apply]
  rw [show (G⁻¹ *ᵥ Pi.single 0 t) 0 = G⁻¹ 0 0 * t from dotProduct_single ..]
  rfl

/-- Open part of `RootReg`, useful also on neighborhoods where one has not imposed
symmetry (the root function remains smooth at nonzero momentum). -/
structure RootOpen (G : Mat 4 4) : Prop where
  det_ne : G.det ≠ 0
  timelike : G⁻¹ 0 0 < 0
  pos (ξ : V 3) : ξ ≠ 0 → 0 < vecT 0 ξ ⬝ᵥ (G⁻¹ *ᵥ vecT 0 ξ)

lemma RootReg.base (h : RootReg G) : RootOpen G := ⟨h.det_ne, h.timelike, h.pos⟩

namespace RootOpen
variable (h : RootOpen G)
include h

lemma reg (hs : Gᵀ = G) : RootReg G := ⟨hs, h.det_ne, h.timelike, h.pos⟩

private lemma lt_disc (hx : ξ ≠ 0) : B G ξ ^ 2 < disc G ξ := by
  rw [disc_eq]
  have hc : 0 < C G ξ := h.pos ξ hx
  rarith [h.timelike * hc]

lemma disc_pos (hx : ξ ≠ 0) : 0 < disc G ξ :=
  (sq_nonneg _).trans_lt (h.lt_disc hx)

lemma disc_nonneg (ξ : V 3) : 0 ≤ disc G ξ := by
  by_cases hx : ξ = 0
  · rw [hx, disc, vecT_zero_zero, zero_dotProduct, mul_zero, sub_zero]
    exact sq_nonneg _
  exact (h.disc_pos hx).le

lemma hroot_pos (s : Sense) (hx : ξ ≠ 0) : 0 < hroot G s ξ := by
  rw [hroot_eq]
  refine div_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt ?_)) (neg_pos.mpr h.timelike)
  rw [mul_pow, val_sq, one_mul]
  exact h.lt_disc hx

lemma hroot_nonneg (s : Sense) (ξ : V 3) : 0 ≤ hroot G s ξ := by
  by_cases hx : ξ = 0
  · rw [hx, hroot_zero]
  exact (h.hroot_pos s hx).le

lemma time_rootVec (s : Sense) (ξ : V 3) :
    rootVec G s ξ 0 = s.val * Real.sqrt (disc G ξ) := by
  have hq : hroot G s ξ * (-G⁻¹ 0 0) = Real.sqrt (disc G ξ) - s.val * B G ξ :=
    (div_mul_cancel₀ _ (neg_ne_zero.mpr h.timelike.ne))
  rw [rootVec, rootCov, time_eq]
  rarith [hq * s.val, val_sq s * B G ξ]

lemma time_mul_pos (s : Sense) (hx : ξ ≠ 0) :
    0 < s.val * rootVec G s ξ 0 := by
  rw [h.time_rootVec, ← mul_assoc, ← sq, val_sq, one_mul]
  exact Real.sqrt_pos.mpr (h.disc_pos hx)

lemma time_ne (s : Sense) (hx : ξ ≠ 0) :
    rootVec G s ξ 0 ≠ 0 :=
  right_ne_zero_of_mul (h.time_mul_pos s hx).ne'

private lemma time_factor (t : ℝ) (s : Sense) :
    G⁻¹ 0 0 * (t + s.val * hroot G s ξ) =
      G⁻¹ 0 0 * t + B G ξ - s.val * Real.sqrt (disc G ξ) := by
  rw [← h.time_rootVec, rootVec, rootCov, time_eq]
  rarith

lemma time_rootRay (s : Sense) (hx : ξ ≠ 0) : rootRay G s ξ 0 = 1 :=
  inv_mul_cancel₀ (h.time_ne s hx)

lemma lower_rootVec (s : Sense) (ξ : V 3) : G *ᵥ rootVec G s ξ = rootCov G s ξ := by
  rw [rootVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_ne), one_mulVec]

end RootOpen

namespace RootReg
variable (h : RootReg G)
include h

private lemma quad (t : ℝ) :
    vecT t ξ ⬝ᵥ (G⁻¹ *ᵥ vecT t ξ) =
      G⁻¹ 0 0 * t ^ 2 + 2 * t * B G ξ + C G ξ := by
  conv => lhs; lhs; rw [vecT_split]
  rw [add_dotProduct, single_dotProduct, time_eq, vecT_split t, mulVec_add, dotProduct_add,
      swap_pair h.inv_symm _ (Pi.single _ _), single_dotProduct, B, C]
  rarith

lemma factor (t : ℝ) (s : Sense) (ξ : V 3) :
    vecT t ξ ⬝ᵥ (G⁻¹ *ᵥ vecT t ξ) =
      G⁻¹ 0 0 * (t + s.val * hroot G s ξ) * (t + (-s).val * hroot G (-s) ξ) := by
  apply mul_right_cancel₀ h.timelike.ne
  rw [h.quad, mul_assoc (_ * (t + _)), mul_comm (t + (-s).val * _)]
  rw [h.base.time_factor, h.base.time_factor, Sense.val_neg]
  rarith [val_sq s * (Real.sqrt (disc G ξ)) ^ 2,
    Real.sq_sqrt (h.base.disc_nonneg ξ), disc_eq (G := G) (ξ := ξ)]

lemma null (s : Sense) (ξ : V 3) :
    rootCov G s ξ ⬝ᵥ rootVec G s ξ = 0 := by
  rw [rootVec, rootCov, h.factor _ s, neg_add_cancel, mul_zero, zero_mul]

lemma null_iff (s : Sense) (p : V 4) :
    p ⬝ᵥ (G⁻¹ *ᵥ p) = 0 ↔
      p = rootCov G s (space p) ∨ p = rootCov G (-s) (space p) := by
  have eqn (r : Sense) :
      p 0 + r.val * hroot G r (space p) = 0 ↔ p = rootCov G r (space p) := by
    rw [add_eq_zero_iff_eq_neg]
    exact ⟨fun hp => by rw [rootCov, ← hp, vecT_space], fun hp => congrFun hp 0⟩
  rw [← eqn, ← eqn]
  conv_lhs => rw [← vecT_space p, h.factor _ s]
  rw [mul_eq_zero, mul_eq_zero, or_iff_right h.timelike.ne]

lemma rootCov_of_sign (s : Sense) {p : V 4} (hp : p ⬝ᵥ (G⁻¹ *ᵥ p) = 0)
    (hs : s.val * p 0 < 0) :
    p = rootCov G s (space p) := by
  rcases (h.null_iff s _).mp hp with e | e
  · exact e
  rw [e, rootCov, vecT_zero, Sense.val_neg, neg_mul, neg_neg,
    ← mul_assoc, ← sq, val_sq, one_mul] at hs
  exact False.elim ((h.base.hroot_nonneg _ _).not_gt hs)

lemma rootCov_of_velocity (s : Sense) {p : V 4} (hp : p ⬝ᵥ (G⁻¹ *ᵥ p) = 0)
    (hs : 0 < s.val * (G⁻¹ *ᵥ p) 0) :
    p = rootCov G s (space p) := by
  rcases (h.null_iff s _).mp hp with e | e
  · exact e
  rw [e, ← rootVec, h.base.time_rootVec, Sense.val_neg, neg_mul, mul_neg, ← mul_assoc,
    ← sq, val_sq, one_mul, neg_pos] at hs
  exact False.elim ((Real.sqrt_nonneg _).not_gt hs)

lemma space_ne {p : V 4} (hp : p ⬝ᵥ (G⁻¹ *ᵥ p) = 0)
    (hz : p ≠ 0) : space p ≠ 0 := by
  intro he
  rcases (h.null_iff .pos _).mp hp with e | e <;>
    exact hz (by rw [e, he, rootCov, hroot_zero, mul_zero, neg_zero, vecT_zero_zero])

lemma rootRay_null (s : Sense) (ξ : V 3) :
    rootRay G s ξ ⬝ᵥ (G *ᵥ rootRay G s ξ) = 0 := by
  rw [rootRay_eq, mulVec_smul, h.base.lower_rootVec, smul_dotProduct, dotProduct_smul,
    dotProduct_comm, h.null, smul_zero, smul_zero]

lemma dot_space_rootRay (s : Sense) (hx : ξ ≠ 0) :
    ξ ⬝ᵥ space (rootRay G s ξ) = s.val * hroot G s ξ := by
  have e : rootCov G s ξ ⬝ᵥ rootRay G s ξ = 0 := by
    rw [rootRay_eq, dotProduct_smul, h.null, smul_zero]
  rw [rootCov, dot_vecT, h.base.time_rootRay s hx] at e
  rarith [e]

end RootReg

/-! ## Empty space -/

lemma eta_det : ESU.eta.det = -1 := by
  rw [ESU.eta, det_diagonal, Fin.prod_univ_succ]
  simp only [vecT_zero, vecT_succ, Finset.prod_const_one, mul_one]

lemma eta_inv : ESU.eta⁻¹ = ESU.eta := by
  apply Matrix.inv_eq_left_inv
  rw [ESU.eta, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg _ (funext ?_)
  intro i
  cases i using Fin.cases with
  | zero => rw [vecT_zero, neg_mul_neg, one_mul]
  | succ i => rw [vecT_succ, one_mul]

lemma eta_time : ESU.eta 0 0 = -1 :=
  (diagonal_apply_eq ..).trans (vecT_zero ..)

lemma eta_vecT (a : ℝ) (ξ : V 3) : ESU.eta *ᵥ vecT a ξ = vecT (-a) ξ := by
  funext i
  rw [ESU.eta, mulVec_diagonal]
  cases i using Fin.cases with
  | zero => rw [vecT_zero, vecT_zero, vecT_zero, neg_one_mul]
  | succ i => rw [vecT_succ, vecT_succ, vecT_succ, one_mul]

lemma eta_reg : RootReg ESU.eta where
  symm := diagonal_transpose _
  det_ne := by rw [eta_det]; exact neg_ne_zero.mpr one_ne_zero
  timelike := by rw [eta_inv, eta_time]; exact neg_one_lt_zero
  pos ξ hx := by
    rw [eta_inv, eta_vecT, dot_vecT, zero_mul, zero_add, space_vecT, ← rad_sq]
    exact sq_pos_of_pos (rad_pos_iff.mpr hx)

lemma empty_good : Good empty :=
  ⟨fun _ => eta_reg, fun _ _ => contDiffAt_const⟩

lemma hroot_eta (s : Sense) (ξ : V 3) : hroot ESU.eta s ξ = rad ξ := by
  simp only [hroot, eta_inv, eta_time, eta_vecT, neg_zero, dot_vecT, zero_add,
    space_vecT, vecT_zero, sq, neg_one_mul, sub_neg_eq_add, mul_zero, sub_zero, neg_neg,
    div_one, rad]

lemma rootVec_eta (s : Sense) (ξ : V 3) :
    rootVec ESU.eta s ξ = vecT (s.val * rad ξ) ξ := by
  rw [rootVec, eta_inv, rootCov, hroot_eta, eta_vecT, neg_neg]

lemma space_rootRay_eta (s : Sense) (ξ : V 3) :
    space (rootRay ESU.eta s ξ) = s.val • dir ξ := by
  have hi : s.val⁻¹ = s.val := inv_eq_of_mul_eq_one_right (by rw [← sq, val_sq])
  rw [rootRay_eq, rootVec_eta, vecT_zero, ← vecT_smul, space_vecT, mul_inv, hi, dir, smul_smul]

/-! ## Regularity -/

open scoped FastInstances.Normed

lemma vecT_eq_tx : (vecT : ℝ → V 3 → V 4) = tx := by
  funext a ξ i; fin_cases i <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
  {x : E} {A : E → Mat 4 4} {u : E → V 3}

lemma cd_vecT {r : E → ℝ} (hr : ContDiffAt ℝ k r x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun y => vecT (r y) (u y)) x := by
  rw [vecT_eq_tx]
  exact hr.tx hu

lemma tan_vecT {r : E → ℝ} {b : ℝ} {v : V 3} {w : E}
    (hr : HasTan x w r b) (hu : HasTan x w u v) :
    HasTan x w (fun y => vecT (r y) (u y)) (vecT b v) := by
  rw [vecT_eq_tx]
  exact hr.tx hu

lemma cd_space {v : E → V 4} (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => space (v y)) x := hv.sp

namespace RootOpen

variable (h : RootOpen (A x))
include h

private lemma cdC (hA : ContDiffAt ℝ k A x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun y => C (A y) (u y)) x := by
  have hv := cd_vecT (contDiffAt_const (c := 0)) hu
  exact hv.dotProduct ((hA.matrix_inv h.det_ne).matrix_mulVec hv)

lemma cd_hroot (s : Sense) (hA : ContDiffAt ℝ k A x) (hu : ContDiffAt ℝ k u x) (hx : u x ≠ 0) :
    ContDiffAt ℝ k (fun y => hroot (A y) s (u y)) x := by
  have hi := hA.matrix_inv h.det_ne
  have ha := hi.matrix_elem 0 0
  have hb : ContDiffAt ℝ k (fun y => B (A y) (u y)) x :=
    contDiffAt_pi.mp (hi.matrix_mulVec (cd_vecT contDiffAt_const hu)) 0
  have hd : ContDiffAt ℝ k (fun y => disc (A y) (u y)) x :=
    (hb.pow 2).sub (ha.mul (h.cdC hA hu))
  exact ((hd.sqrt (h.disc_pos hx).ne').sub (contDiffAt_const.mul hb)).div
    ha.neg (neg_ne_zero.mpr h.timelike.ne)

lemma cd_rootCov (s : Sense) (hA : ContDiffAt ℝ k A x) (hu : ContDiffAt ℝ k u x)
    (hx : u x ≠ 0) :
    ContDiffAt ℝ k (fun y => rootCov (A y) s (u y)) x :=
  cd_vecT (contDiffAt_const.mul (h.cd_hroot s hA hu hx)).neg hu

lemma cd_rootVec (s : Sense) (hA : ContDiffAt ℝ k A x) (hu : ContDiffAt ℝ k u x)
    (hx : u x ≠ 0) :
    ContDiffAt ℝ k (fun y => rootVec (A y) s (u y)) x :=
  (hA.matrix_inv h.det_ne).matrix_mulVec (h.cd_rootCov s hA hu hx)

lemma cd_rootRay (s : Sense) (hA : ContDiffAt ℝ k A x) (hu : ContDiffAt ℝ k u x)
    (hx : u x ≠ 0) :
    ContDiffAt ℝ k (fun y => rootRay (A y) s (u y)) x := by
  have hv := h.cd_rootVec s hA hu hx
  exact ((contDiffAt_pi.mp hv 0).inv (h.time_ne s hx)).smul hv

end RootOpen

lemma RootOpen.eventually (h : RootOpen G) : ∀ᶠ H in 𝓝 G, RootOpen H := by
  have hd : ∀ᶠ H in 𝓝 G, H.det ≠ 0 :=
    (contDiff_det (k := 0)).continuous.continuousAt.eventually_ne h.det_ne
  have ht : ∀ᶠ H in 𝓝 G, H⁻¹ 0 0 < 0 :=
    ((contDiffAt_matrix_inv (k := 0) h.det_ne).matrix_elem 0 0).continuousAt.eventually
      (gt_mem_nhds h.timelike)
  have hp : ∀ᶠ H in 𝓝 G, ∀ u ∈ {u : V 3 | rad u = 1}, 0 < C H u := by
    refine (isCompact_rad_eq 1).eventually_forall_of_forall_eventually ?_
    intro u hu
    have hx : u ≠ 0 := rad_eq_zero.not.mp (by rw [show rad u = _ from hu]; exact one_ne_zero)
    have hc : ContDiffAt ℝ 0 (Function.uncurry C) (G,u) :=
      RootOpen.cdC h contDiffAt_fst contDiffAt_snd
    exact hc.continuousAt.eventually (lt_mem_nhds (h.pos u hx))
  filter_upwards [hd, ht, hp] with H hd' ht' hp'
  refine ⟨hd', ht', fun ξ hx => ?_⟩
  have hr := rad_pos_iff.mpr hx
  rw [← rad_smul_dir ξ, vecT_smul_zero, mulVec_smul, dotProduct_smul, smul_dotProduct]
  exact mul_pos hr (mul_pos hr (hp' _ (rad_dir hx)))

lemma RootReg.eventually (h : RootReg G) : ∀ᶠ H in 𝓝 G, Hᵀ = H → RootReg H :=
  h.base.eventually.mono fun _ h₁ => h₁.reg

/-! ## First variation -/

/-- Real version of `readRoot`: variation of minus the signed root at
fixed spatial covector, for symmetric variations `J`. -/
def readReal (G : Mat 4 4) (s : Sense) (ξ : V 3) (J : Mat 4 4) : ℝ :=
  let v := rootVec G s ξ
  (v ⬝ᵥ (J *ᵥ v)) / (2 * v 0)

lemma readReal_zero (G : Mat 4 4) (s : Sense) (ξ : V 3) : readReal G s ξ 0 = 0 := by
  simp only [readReal, zero_mulVec, dotProduct_zero, zero_div]

lemma tan_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : E} {f g : E → F} {a b : F}
    (hf : HasTan x v f a) (hg : HasTan x v g b) (he : f =ᶠ[𝓝 x] g) :
    a = b := by rw [← hf.eq, he.fderiv_eq, hg.eq]

lemma tan_line (x v : E) : HasTan (0 : ℝ) 1 (fun t => x + t • v) v := by
  tangent_deriv
  rw [one_smul, smul_zero, add_zero, zero_add]

private lemma variation {s : Sense} {w : E} {J : Mat 4 4} {z : V 3} {d : ℝ}
    (he : ∀ᶠ y in 𝓝 x, RootReg (A y)) (hx : u x ≠ 0)
    (ha : HasTan x w A J) (hu : HasTan x w u z)
    (hd : HasTan x w (fun y => s.val * hroot (A y) s (u y)) d) :
    d = z ⬝ᵥ space (rootRay (A x) s (u x)) - readReal (A x) s (u x) J := by
  have h := he.self_of_nhds
  let p := rootCov (A x) s (u x)
  let v := rootVec (A x) s (u x)
  let r := vecT (-d) z
  let B := (A x)⁻¹
  have hp : HasTan x w (fun y => rootCov (A y) s (u y)) r := tan_vecT hd.neg hu
  -- Differentiate the null relation.
  have eqn : r ⬝ᵥ v + p ⬝ᵥ ((-(B * J * B)) *ᵥ p + B *ᵥ r) = 0 :=
    tan_eq (hp.dot ((ha.matrix_inv h.det_ne).mulVec hp)) (HasTan.const x w 0)
      (he.mono fun _ h' => h'.null s _)
  have hs : Bᵀ = B := h.inv_symm
  have hpv : B *ᵥ p = v := rfl
  rw [dotProduct_add, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, hpv, ← mulVec_mulVec,
    swap_pair hs p, hpv, swap_pair hs p, hpv, dotProduct_comm (J *ᵥ v), dot_vecT] at eqn
  change d = z ⬝ᵥ ((v 0)⁻¹ • space v) - (v ⬝ᵥ (J *ᵥ v)) / (2 * v 0)
  rw [dotProduct_smul, smul_eq_mul, div_eq_mul_inv, mul_inv]
  have hv : v 0 ≠ 0 := h.base.time_ne s hx
  rarith [eqn * (v 0)⁻¹, mul_inv_cancel₀ hv * d]

lemma RootOpen.cd_signed (h : RootOpen G) (s : Sense) (hx : ξ ≠ 0) :
    ContDiffAt ℝ k (fun p : Mat 4 4 × V 3 => s.val * hroot p.1 s p.2) (G,ξ) :=
  contDiffAt_const.mul (RootOpen.cd_hroot h s contDiffAt_fst contDiffAt_snd hx)

lemma RootReg.fderiv_signed (h : RootReg G) (s : Sense) (hx : ξ ≠ 0)
    {J : Mat 4 4} (hJ : Jᵀ = J) (z : V 3) :
    fderiv ℝ (fun p : Mat 4 4 × V 3 => s.val * hroot p.1 s p.2) (G,ξ) (J,z) =
    z ⬝ᵥ space (rootRay G s ξ) - readReal G s ξ J := by
  have hf := h.base.cd_signed (k := 1) s hx
  -- Take directional derivative on the line of symmetric metrics.
  let A' := fun t : ℝ => G + t • J
  let u' := fun t : ℝ => ξ + t • z
  have hA : HasTan 0 1 A' J := tan_line ..
  have hu : HasTan 0 1 u' z := tan_line ..
  have ea : A' 0 = G := by simp only [A', zero_smul, add_zero]
  have eu : u' 0 = ξ := by simp only [u', zero_smul, add_zero]
  rw [← ea, ← eu] at hf ⊢
  have ht := hA.diff.continuousAt.tendsto
  rw [ea] at ht
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), RootReg (A' t) :=
    (ht.eventually h.eventually).mono fun t H => H (by
      dsimp only [A']; rw [transpose_add, transpose_smul, h.symm, hJ])
  exact variation he (eu ▸ hx) hA hu
    ((hA.prod hu).comp (.of_diff (hf.differentiableAt one_ne_zero)))

lemma tan_signed (s : Sense) {w : E} {J : Mat 4 4} {z : V 3}
    (ha : HasTan x w A J) (hu : HasTan x w u z)
    (h : RootReg (A x)) (hx : u x ≠ 0) (hJ : Jᵀ = J) :
    HasTan x w (fun y => s.val * hroot (A y) s (u y))
      (z ⬝ᵥ space (rootRay (A x) s (u x)) - readReal (A x) s (u x) J) := by
  have hf := h.base.cd_signed (k := 1) s hx
  rw [← h.fderiv_signed s hx hJ z]
  exact (ha.prod hu).comp (.of_diff (hf.differentiableAt one_ne_zero))

lemma RootReg.fderiv_momentum (h : RootReg G) (s : Sense) (hx : ξ ≠ 0) (z : V 3) :
    fderiv ℝ (fun p => s.val * hroot G s p) ξ z = z ⬝ᵥ space (rootRay G s ξ) := by
  rw [(tan_signed s (.const ξ z G) (.id _ _) h hx transpose_zero).eq,
    readReal_zero, sub_zero]

lemma RootOpen.cd_readReal {B : E → Mat 4 4} (h : RootOpen (A x)) (s : Sense)
    (hA : ContDiffAt ℝ k A x) (hu : ContDiffAt ℝ k u x)
    (hx : u x ≠ 0) (hB : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (fun y => readReal (A y) s (u y) (B y)) x := by
  have hv := h.cd_rootVec s hA hu hx
  exact (hv.dotProduct (hB.matrix_mulVec hv)).div
    (contDiffAt_const.mul (contDiffAt_pi.mp hv 0)) (mul_ne_zero two_ne_zero (h.time_ne s hx))

section Complex

variable (G : Mat 4 4) (s : Sense) (ξ : V 3) (J : Matrix (Fin 4) (Fin 4) ℂ)

private lemma readRoot_eq :
    readRoot G s ξ J =
    let w := fun i => Complex.ofReal (rootVec G s ξ i)
    (w ⬝ᵥ (J *ᵥ w)) / Complex.ofReal (2 * rootVec G s ξ 0) := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

lemma readRoot_re :
    (readRoot G s ξ J).re = readReal G s ξ (J.map Complex.re) := by
  simp only [readRoot_eq, Complex.div_ofReal_re, readReal, mulVec, dotProduct, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    Matrix.map_apply]

lemma readRoot_im :
    (readRoot G s ξ J).im = readReal G s ξ (J.map Complex.im) := by
  simp only [readRoot_eq, Complex.div_ofReal_im, readReal, mulVec, dotProduct, Complex.im_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero,
    zero_add, Matrix.map_apply]

end Complex

/-! ## Equivariance under orthogonal spatial frame changes -/

section Rotation

variable (R : Mat 3 3) (B : Mat 4 4)
  (ho : Bᵀ * B = 1) (hv : ∀ a ξ, B *ᵥ vecT a ξ = vecT a (R *ᵥ ξ))
  (G : Mat 4 4) (s : Sense) (ξ : V 3)

include ho in
lemma inv_rot_mulVec (p : V 4) :
    (B * G * Bᵀ)⁻¹ *ᵥ (B *ᵥ p) = B *ᵥ (G⁻¹ *ᵥ p) := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv ho, inv_eq_right_inv ho,
    mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ho, Matrix.mul_one, mulVec_mulVec]

include hv in
lemma rot_time (p : V 4) : (B *ᵥ p) 0 = p 0 := by
  rw [← vecT_space p, hv, vecT_zero, vecT_zero]

include ho in
lemma rot_dot (p q : V 4) : (B *ᵥ p) ⬝ᵥ (B *ᵥ q) = p ⬝ᵥ q := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ho, one_mulVec]

include ho hv

lemma hroot_rot :
    hroot (B * G * Bᵀ) s (R *ᵥ ξ) = hroot G s ξ := by
  have col (A : Mat 4 4) : A 0 0 = (A *ᵥ vecT 1 (0 : V 3)) 0 := by
    rw [vecT_split, vecT_zero_zero, add_zero]
    exact ((dotProduct_single ..).trans (mul_one _)).symm
  have ha : (B * G * Bᵀ)⁻¹ 0 0 = G⁻¹ 0 0 := by
    have e := hv 1 0
    rw [mulVec_zero] at e
    rw [col (B * G * Bᵀ)⁻¹, ← e, inv_rot_mulVec _ ho, rot_time R _ hv, ← col]
  simp only [hroot, ha, ← hv, inv_rot_mulVec _ ho, rot_time R _ hv, rot_dot _ ho]

lemma rootCov_rot :
    rootCov (B * G * Bᵀ) s (R *ᵥ ξ) = B *ᵥ rootCov G s ξ := by
  rw [rootCov, hroot_rot _ _ ho hv, rootCov, hv]

lemma rootVec_rot :
    rootVec (B * G * Bᵀ) s (R *ᵥ ξ) = B *ᵥ rootVec G s ξ := by
  rw [rootVec, rootCov_rot _ _ ho hv, inv_rot_mulVec _ ho, rootVec]

lemma rootRay_rot :
    rootRay (B * G * Bᵀ) s (R *ᵥ ξ) = B *ᵥ rootRay G s ξ := by
  rw [rootRay_eq, rootVec_rot _ _ ho hv, rot_time R _ hv, rootRay_eq, mulVec_smul]

end Rotation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray
