module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Algebra of a frame slot

Polynomial charts and their spacetime Jacobians, changes to
precomposition coordinates for variations, dilations. No equation or
metric used here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {a : ℕ} {k : ℕ∞ω}

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] {f : E → F}

def linCL (h : IsLinearMap ℝ f) : E →L[ℝ] F :=
  (h.mk' f).toContinuousLinearMap

lemma lin_contDiff (h : IsLinearMap ℝ f) : ContDiff ℝ k f :=
  (linCL h).contDiff

lemma lin_hasDerivAt (h : IsLinearMap ℝ f) {x : ℝ → E} {t : ℝ} {v : E}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => f (x s)) (f v) t :=
  (linCL h).hasFDerivAt.comp_hasDerivAt t hx

end Linear

namespace Slot

/-! ### Components -/

section

variable (p : V 2 → ℝ) (v : ℝ) (b : V 2) (m : Mat 2 2) (w : ℝ)

@[simp] lemma c_mk : (mk (a := a) p v b m w).c = v := rfl
@[simp] lemma B_mk : (mk (a := a) p v b m w).B = b := rfl
@[simp] lemma A_mk : (mk (a := a) p v b m w).A = m := rfl
@[simp] lemma spin_mk : (mk (a := a) p v b m w).spin = w := rfl

lemma P_mk : (mk (a := a) p v b m w).P = Taylor.cut a p :=
  Taylor.unpack_pack

variable {p}

lemma P_mk_of_isPoly (hp : Taylor.IsPoly a p) : (mk (a := a) p v b m w).P = p :=
  hp.unpack_pack

end

variable (s : Slot a)

lemma poly_P : Taylor.IsPoly a s.P := Taylor.isPolyOn_unpack

lemma coeff_P (k : Taylor.through (Fin 2) a) : Taylor.coeff s.P k = s (.ang k) :=
  Taylor.coeff_unpack _ k

lemma mk_eta : mk s.P s.c s.B s.A s.spin = s := by
  funext i
  cases i with
  | ang k => exact coeff_P s k
  | scale | move _ | mat _ _ | spin => rfl

lemma ext {s u : Slot a} (hp : s.P = u.P) (hc : s.c = u.c) (hb : s.B = u.B) (ha : s.A = u.A)
    (hs : s.spin = u.spin) : s = u :=
  s.mk_eta.symm.trans (by rw [hp, hc, hb, ha, hs, mk_eta])

lemma lin_c : IsLinearMap ℝ (c (a := a)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma contDiff_c : ContDiff ℝ k (c (a := a)) := lin_contDiff lin_c

lemma lin_B : IsLinearMap ℝ (B (a := a)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma contDiff_B : ContDiff ℝ k (B (a := a)) := lin_contDiff lin_B

lemma lin_A : IsLinearMap ℝ (A (a := a)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma contDiff_A : ContDiff ℝ k (A (a := a)) := lin_contDiff lin_A

lemma lin_spin : IsLinearMap ℝ (spin (a := a)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma contDiff_spin : ContDiff ℝ k (spin (a := a)) := lin_contDiff lin_spin

lemma lin_norms : IsLinearMap ℝ (norms (a := a)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma contDiff_norms : ContDiff ℝ k (norms (a := a)) := lin_contDiff lin_norms

lemma lin_P (θ : V 2) : IsLinearMap ℝ (fun s : Slot a => s.P θ) :=
  ⟨fun s u => Taylor.unpack_add (fun k => s (.ang k)) (fun k => u (.ang k)) θ,
    fun r s => Taylor.unpack_smul (fun k => s (.ang k)) θ r⟩

lemma lin_y (θ : V 2) : IsLinearMap ℝ (fun s : Slot a => s.y θ) := by
  unfold y
  constructor
  · intro s u
    rw [lin_B.map_add, lin_A.map_add, Matrix.add_mulVec, add_add_add_comm]
  · intro r s
    rw [lin_B.map_smul, lin_A.map_smul, Matrix.smul_mulVec, smul_add]

lemma lin_X (x : V 3) : IsLinearMap ℝ (fun s : Slot a => s.X x) := by
  unfold X
  constructor
  · intro s u
    rw [(lin_y _).map_add, (lin_P _).map_add, lin_c.map_add, add_mul, add_add_add_comm, tx_add]
  · intro r s
    rw [(lin_y _).map_smul, (lin_P _).map_smul, lin_c.map_smul, smul_eq_mul, smul_eq_mul,
      mul_assoc, ← mul_add, tx_smul]

@[simp] lemma sp_X (x : V 3) : sp (s.X x) = s.y (sp x) := sp_tx _ _

lemma X_v (x : V 3) : s.X x 0 = s.P (sp x) + s.c * x 0 := rfl

lemma profile_eq (θ : V 2) : s.profile θ = s.X (tx 0 θ) := by
  simp [X, profile]

lemma lin_profile (θ : V 2) : IsLinearMap ℝ (fun s : Slot a => s.profile θ) := by
  simp only [profile_eq]
  exact lin_X _

@[simp] lemma y_zero : s.y 0 = s.B := by simp [y]
lemma X_zero : s.X 0 = tx (s.P 0) s.B := by simp [X]
@[simp] lemma profile_zero : s.profile 0 = s.X 0 := by rw [profile_eq, tx_zero_zero]

lemma poly_y : Taylor.IsPoly 1 s.y :=
  (Taylor.IsPoly.const _).add
    (Taylor.IsPoly.id.clm (Matrix.mulVecLin s.A).toContinuousLinearMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : E → Slot a} {x : E → V 3} {θ : E → V 2} {z : E}

lemma cd_P (hb : ContDiffAt ℝ k b z) (hθ : ContDiffAt ℝ k θ z) :
    ContDiffAt ℝ k (fun w => (b w).P (θ w)) z := by
  exact ContDiffAt.sum (fun i _ =>
    ((Taylor.contDiff_mon i.val).comp_contDiffAt z hθ).smul (contDiffAt_pi.mp hb (.ang i)))

lemma cd_y (hb : ContDiffAt ℝ k b z) (hθ : ContDiffAt ℝ k θ z) :
    ContDiffAt ℝ k (fun w => (b w).y (θ w)) z :=
  (contDiff_B.comp_contDiffAt z hb).add ((contDiff_A.comp_contDiffAt z hb).matrix_mulVec hθ)

lemma cd_X (hb : ContDiffAt ℝ k b z) (hx : ContDiffAt ℝ k x z) :
    ContDiffAt ℝ k (fun w => (b w).X (x w)) z :=
  ((cd_P hb hx.sp).add ((contDiff_c.comp_contDiffAt z hb).mul (contDiffAt_pi.mp hx 0))).tx
    (cd_y hb hx.sp)

lemma cd_profile (hb : ContDiffAt ℝ k b z) (hθ : ContDiffAt ℝ k θ z) :
    ContDiffAt ℝ k (fun w => (b w).profile (θ w)) z :=
  (cd_P hb hθ).tx (cd_y hb hθ)

lemma contDiff_X : ContDiff ℝ k s.X :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_X contDiffAt_const contDiffAt_id

lemma diff_X : Differentiable ℝ s.X :=
  s.contDiff_X.differentiable one_ne_zero

lemma ext_X {s u : Slot a} (h : s.X = u.X) (hspin : s.spin = u.spin) : s = u := by
  have hp : s.P = u.P := by
    funext η
    simpa [X_v] using congrFun (congrFun h (tx 0 η)) 0
  have hy (η) : s.y η = u.y η := by
    simpa using congrArg sp (congrFun h (tx 0 η))
  have hb : s.B = u.B := by simpa using hy 0
  refine ext hp ?_ hb ?_ hspin
  · simpa [X_v, hp] using congrFun (congrFun h (tx 1 0)) 0
  · ext i j
    have e := hy (Pi.single j 1)
    rw [y, y, hb, add_right_inj] at e
    simpa [Matrix.mulVec] using congrFun e i

/-! ### Openness and inversion -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Positive.eventually {A : Mat 2 2} (h : Positive A) :
    ∀ᶠ x in 𝓝 A, Positive x := by
  have h1 := (contDiffAt_id (𝕜 := ℝ) (n := 0) (x := A))
  have h2 i := (h1.matrix_elem i i).continuousAt.eventually (lt_mem_nhds (h.diag i))
  filter_upwards [h1.matrix_det.continuousAt.eventually (lt_mem_nhds h.det),
    eventually_all.mpr h2] with y hy hy'
  exact ⟨hy, hy'⟩

lemma OK.det_ne {s : Slot a} (hs : s.OK) : s.A.det ≠ 0 :=
  hs.positive.det.ne'

lemma OK.unit_det {s : Slot a} (hs : s.OK) : IsUnit s.A.det :=
  isUnit_iff_ne_zero.mpr hs.det_ne

lemma OK.normsOK {s : Slot a} (hs : s.OK) : s.norms.normsOK :=
  fun i => Fin.cases hs.c_pos hs.positive.diag i

lemma OK.eventually {s : Slot a} (hs : s.OK) : ∀ᶠ x in 𝓝 s, x.OK := by
  filter_upwards [(contDiff_c (k := 0)).continuous.continuousAt.eventually
      (lt_mem_nhds hs.c_pos), (contDiff_A (k := 0)).continuous.continuousAt.eventually
      hs.positive.eventually] with x hx hx'
  exact ⟨hx, hx'⟩

lemma cd_inv (hb : ContDiffAt ℝ k b z) (hx : ContDiffAt ℝ k x z) (ho : (b z).OK) :
    ContDiffAt ℝ k (fun w => (b w).inv (x w)) z := by
  have hθ := ((contDiff_A.comp_contDiffAt z hb).matrix_inv ho.det_ne).matrix_mulVec
    (hx.sp.sub (contDiff_B.comp_contDiffAt z hb))
  exact (((contDiffAt_pi.mp hx 0).sub (cd_P hb hθ)).div
    (contDiff_c.comp_contDiffAt z hb) ho.c_pos.ne').tx hθ

variable {s}

lemma OK.inv_X (hs : s.OK) (x : V 3) : s.inv (s.X x) = x := by
  simp only [inv, sp_X, X_v, y, add_sub_cancel_left, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hs.unit_det, Matrix.one_mulVec]
  rw [mul_div_cancel_left₀ _ hs.c_pos.ne', tx_sp]

lemma OK.X_inv (hs : s.OK) (x : V 3) : s.X (s.inv x) = x := by
  simp only [inv, X, y, tx_zero, sp_tx, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hs.unit_det, Matrix.one_mulVec]
  rw [mul_div_cancel₀ _ hs.c_pos.ne', add_sub_cancel, add_sub_cancel, tx_sp]

lemma OK.contDiff_inv (hs : s.OK) : ContDiff ℝ k s.inv :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_inv contDiffAt_const contDiffAt_id hs

lemma OK.diff_inv (hs : s.OK) : Differentiable ℝ s.inv :=
  hs.contDiff_inv.differentiable one_ne_zero

lemma OK.jac_inv_mul_DX (hs : s.OK) (x : V 3) :
    jacmat s.inv (s.X x) * s.DX x = 1 := by
  have e : s.inv ∘ s.X = id := funext hs.inv_X
  rw [DX, ← jacmat_comp (hs.diff_inv _) (s.diff_X x), e, jacmat_id]

lemma OK.jac_inv (hs : s.OK) (x : V 3) : jacmat s.inv (s.X x) = (s.DX x)⁻¹ :=
  (Matrix.inv_eq_left_inv (hs.jac_inv_mul_DX x)).symm

/-! ### Spatial Jacobian -/

variable (s)

lemma y_deriv {f : ℝ → V 2} {v : V 2} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun t => s.y (f t)) (s.A *ᵥ v) t :=
  ((lin_hasDerivAt (Matrix.mulVecLin s.A).isLinear hf).const_add _)

lemma DX_mulVec (x v : V 3) :
    s.DX x *ᵥ v =
      tx (grad s.P (sp x) ⬝ᵥ sp v + s.c * v 0) (s.A *ᵥ sp v) := by
  let f := fun t : ℝ => x + t • v
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const v).const_add x
  have e : f 0 = x := by simp [f]
  rw [DX, jacmat_mulVec, grad_dot, ← e]
  refine ((s.diff_X _).hasFDerivAt.comp_hasDerivAt 0 hf).unique ?_
  exact (((s.poly_P.differentiable _).hasFDerivAt.comp_hasDerivAt 0 hf.sp).add
    ((hasDerivAt_pi.mp hf 0).const_mul s.c)).tx (s.y_deriv hf.sp)

lemma DX_i0 (x : V 3) (i : Fin 3) : s.DX x i 0 = tx s.c 0 i := by
  have h := s.DX_mulVec x (Pi.single 0 1)
  simp [sp_single_zero] at h
  simpa [Matrix.mulVec] using congrFun h i

lemma DX_is (x : V 3) (i : Fin 3) (j : Fin 2) :
    s.DX x i j.succ = tx (grad s.P (sp x) j) (s.A.col j) i := by
  have h := s.DX_mulVec x (Pi.single j.succ 1)
  simp [sp_single_succ] at h
  simpa [Matrix.mulVec, Matrix.col] using congrFun h i

lemma det_DX (x : V 3) : (s.DX x).det = s.c * s.A.det := by
  have h : (s.DX x).submatrix Fin.succ Fin.succ = s.A := by
    ext i j; exact (DX_is ..).trans (tx_succ ..)
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [DX_i0, h]

lemma OK.det_DX_pos {s : Slot a} (hs : s.OK) (x : V 3) : 0 < (s.DX x).det :=
  s.det_DX x ▸ mul_pos hs.c_pos hs.positive.det

lemma OK.unit_DX {s : Slot a} (hs : s.OK) (x : V 3) : IsUnit (s.DX x).det :=
  isUnit_iff_ne_zero.mpr (hs.det_DX_pos x).ne'

lemma cd_grad_P (hb : ContDiffAt ℝ k b z) (hθ : ContDiffAt ℝ k θ z) :
    ContDiffAt ℝ k (fun w => grad (b w).P (θ w)) z := by
  let f : Slot a × V 2 → V 2 → ℝ := fun v => v.1.P
  have h : ContDiffAt ℝ k (fun v => fderiv ℝ (f v) v.2) (b z, θ z) :=
    ContDiffAt.fderiv (cd_P contDiffAt_fst.fst contDiffAt_snd) contDiffAt_snd le_rfl
  have h' := h.comp z (hb.prodMk hθ)
  exact contDiffAt_pi.mpr fun i => h'.clm_apply contDiffAt_const

lemma cd_DX (hb : ContDiffAt ℝ k b z) (hx : ContDiffAt ℝ k x z) :
    ContDiffAt ℝ k (fun w => (b w).DX (x w)) z := by
  have hg := contDiffAt_pi.mp (cd_grad_P hb hx.sp)
  have hA := contDiffAt_matrix.mp (contDiff_A.comp_contDiffAt z hb)
  refine contDiffAt_matrix.mpr fun i j => ?_
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp only [DX_i0]
    exact contDiffAt_pi.mp ((contDiff_c.comp_contDiffAt z hb).tx contDiffAt_const) i
  · simp only [DX_is]
    exact contDiffAt_pi.mp ((hg j').tx (contDiffAt_pi.mpr fun p => hA p j')) i

/-! ### Normal -/

lemma cd_q (hb : ContDiffAt ℝ k b z) (hθ : ContDiffAt ℝ k θ z) (ho : (b z).OK) :
    ContDiffAt ℝ k (fun w => (b w).q (θ w)) z :=
  (((contDiff_A.comp_contDiffAt z hb).matrix_inv ho.det_ne).matrix_transpose.matrix_mulVec
    (cd_grad_P hb hθ)).neg

lemma cd_normal (hb : ContDiffAt ℝ k b z) (hθ : ContDiffAt ℝ k θ z) (ho : (b z).OK) :
    ContDiffAt ℝ k (fun w => (b w).normal (θ w)) z :=
  ((contDiff_c.comp_contDiffAt z hb).inv ho.c_pos.ne').smul
    (contDiffAt_const.tx (cd_q hb hθ ho))

lemma cd_slope (hb : ContDiffAt ℝ k b z) (ho : (b z).OK) :
    ContDiffAt ℝ k (fun w => (b w).slope) z :=
  cd_q hb contDiffAt_const ho

lemma cd_ray (hb : ContDiffAt ℝ k b z) (ho : (b z).OK) :
    ContDiffAt ℝ k (fun w => (b w).ray) z :=
  (cd_X hb contDiffAt_const).prodMk (cd_normal hb contDiffAt_const ho)

lemma cd_pt {t : E → ℝ} (hb : ContDiffAt ℝ k b z) (ht : ContDiffAt ℝ k t z) :
    ContDiffAt ℝ k (fun w => (b w).pt (t w)) z :=
  ht.tx (cd_X hb contDiffAt_const)

@[simp] lemma normal_v (η : V 2) : s.normal η 0 = s.c⁻¹ := by simp [normal]

@[simp] lemma sp_normal (η : V 2) : sp (s.normal η) = s.c⁻¹ • s.q η := by
  simp [normal, sp_smul]

variable {s}

lemma OK.normal_pos (hs : s.OK) (η : V 2) : 0 < s.normal η 0 := by
  simpa only [normal_v] using inv_pos.mpr hs.c_pos

lemma OK.normal_ne (hs : s.OK) (η : V 2) : s.normal η ≠ 0 :=
  fun h => (hs.normal_pos η).ne' (congrFun h 0)

lemma OK.slopeOf_normal (hs : s.OK) (η : V 2) :
    slopeOf (s.normal η) = s.q η := by
  rw [slopeOf, normal_v, sp_normal, inv_inv, smul_inv_smul₀ hs.c_pos.ne']

lemma OK.mulVec_q (hs : s.OK) (η : V 2) :
    s.Aᵀ *ᵥ s.q η = -grad s.P η := by
  rw [q, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ hs.unit_det, Matrix.transpose_one, Matrix.one_mulVec]

lemma OK.q_dot (hs : s.OK) (η v : V 2) :
    s.q η ⬝ᵥ s.A *ᵥ v = -(grad s.P η ⬝ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.mulVec_q, neg_dotProduct]

lemma OK.normal_dot (hs : s.OK) (x v : V 3) :
    s.normal (sp x) ⬝ᵥ s.DX x *ᵥ v = v 0 := by
  rw [DX_mulVec, normal, smul_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ, smul_eq_mul, one_mul]
  rw [← dotProduct, hs.q_dot, add_right_comm, add_neg_cancel, zero_add,
    inv_mul_cancel_left₀ hs.c_pos.ne']

lemma OK.mulVec_normal (hs : s.OK) (x : V 3) :
    (s.DX x)ᵀ *ᵥ s.normal (sp x) = Pi.single 0 1 := by
  funext i
  have h := hs.normal_dot x (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h
  simp only [dotProduct_single, mul_one] at h
  rw [h]; simp [Pi.single_apply, eq_comm]

/-! ### Spacetime Jacobian -/

variable (s) (u : Slot a)

@[simp] lemma Xjet_i0 (x : V 3) (i : Fin 4) :
    s.Xjet u x i 0 = tx 1 (u.X x) i := rfl

@[simp] lemma Xjet_is (x : V 3) (i : Fin 4) (j : Fin 3) :
    s.Xjet u x i j.succ = tx 0 ((s.DX x).col j) i := by simp [Xjet]

lemma Xjet_mulVec (x : V 3) (v : V 4) :
    s.Xjet u x *ᵥ v = tx (v 0) (v 0 • u.X x + s.DX x *ᵥ sp v) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Xjet_i0, Xjet_is, tx_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    rfl

lemma det_Xjet (x : V 3) : (s.Xjet u x).det = s.c * s.A.det := by
  have h : (s.Xjet u x).submatrix Fin.succ Fin.succ = s.DX x := by
    ext i j; exact (Xjet_is s u ..).trans (tx_succ ..)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h, det_DX]

lemma OK.det_Xjet_pos {s : Slot a} (hs : s.OK) (u : Slot a) (x : V 3) :
    0 < (s.Xjet u x).det :=
  s.det_Xjet u x ▸ mul_pos hs.c_pos hs.positive.det

lemma OK.unit_Xjet {s : Slot a} (hs : s.OK) (u : Slot a) (x : V 3) :
    IsUnit (s.Xjet u x).det :=
  isUnit_iff_ne_zero.mpr (hs.det_Xjet_pos u x).ne'

lemma cd_Xjet {u : E → Slot a} (hb : ContDiffAt ℝ k b z) (hu : ContDiffAt ℝ k u z)
    (hx : ContDiffAt ℝ k x z) :
    ContDiffAt ℝ k (fun w => (b w).Xjet (u w) (x w)) z := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp only [Xjet_i0]
    exact contDiffAt_pi.mp (contDiffAt_const.tx (cd_X hu hx)) i
  · simp only [Xjet_is]
    exact contDiffAt_pi.mp (contDiffAt_const.tx (contDiffAt_pi.mpr
      fun _ => contDiffAt_matrix.mp (cd_DX hb hx) _ _)) i

end Slot

section Spacetime

variable {s : ℝ → Slot a} {u : Slot a} {z : V 4}

lemma chart_zero (s : ℝ → Slot a) (z : V 4) : chart s z 0 = z 0 := rfl
lemma unchart_zero (s : ℝ → Slot a) (z : V 4) : unchart s z 0 = z 0 := rfl

lemma chart_tx (s : ℝ → Slot a) (t : ℝ) (x : V 3) :
    chart s (tx t x) = tx t ((s t).X x) := by simp [chart]

lemma unchart_tx (s : ℝ → Slot a) (t : ℝ) (x : V 3) :
    unchart s (tx t x) = tx t ((s t).inv x) := by simp [unchart]

lemma unchart_chart (ho : (s (z 0)).OK) : unchart s (chart s z) = z := by
  rw [chart, unchart_tx, ho.inv_X, tx_sp]

lemma chart_unchart (ho : (s (z 0)).OK) : chart s (unchart s z) = z := by
  rw [unchart, chart_tx, ho.X_inv, tx_sp]

private lemma time_cd : ContDiffAt ℝ k (fun z : V 4 => z 0) z :=
  contDiffAt_pi.mp contDiffAt_id 0

lemma cd_chart (hs : ContDiffAt ℝ k s (z 0)) :
    ContDiffAt ℝ k (chart s) z :=
  time_cd.tx (Slot.cd_X (hs.comp z time_cd) contDiffAt_id.sp)

lemma cd_unchart (hs : ContDiffAt ℝ k s (z 0)) (ho : (s (z 0)).OK) :
    ContDiffAt ℝ k (unchart s) z :=
  time_cd.tx (Slot.cd_inv (hs.comp z time_cd) contDiffAt_id.sp ho)

private lemma time_d : DifferentiableAt ℝ (fun z : V 4 => z 0) z :=
  time_cd.differentiableAt one_ne_zero

lemma diff_chart (hs : DifferentiableAt ℝ s (z 0)) :
    DifferentiableAt ℝ (chart s) z := by
  have h : DifferentiableAt ℝ (fun w : Slot a × V 3 => w.1.X w.2) (s (z 0), sp z) :=
    (Slot.cd_X contDiffAt_fst contDiffAt_snd).differentiableAt one_ne_zero
  exact time_d.tx (h.comp z ((hs.comp z time_d).prodMk differentiableAt_id.sp))

lemma diff_unchart (hs : DifferentiableAt ℝ s (z 0)) (ho : (s (z 0)).OK) :
    DifferentiableAt ℝ (unchart s) z := by
  have h : DifferentiableAt ℝ (fun w : Slot a × V 3 => w.1.inv w.2) (s (z 0), sp z) :=
    (Slot.cd_inv contDiffAt_fst contDiffAt_snd ho).differentiableAt one_ne_zero
  exact time_d.tx (h.comp z ((hs.comp z time_d).prodMk differentiableAt_id.sp))

lemma jac_chart_tx {t : ℝ} (hs : HasDerivAt s u t) (x : V 3) :
    jacmat (chart s) (tx t x) = (s t).Xjet u x := by
  have d : DifferentiableAt ℝ (chart s) (tx t x) := diff_chart hs.differentiableAt
  ext i j
  rw [jacmat_apply]
  refine Fin.cases ?_ (fun j' => ?_) j
  · have h := hasDerivAt_tx_left d
    simp only [chart_tx] at h
    rw [h.unique ((hasDerivAt_id' t).tx (lin_hasDerivAt (Slot.lin_X x) hs))]
    rfl
  · rw [← pd_tx_right d]
    simp only [chart_tx]
    rw [pd_tx (differentiableAt_const t) ((s t).diff_X x), pd_const, Slot.Xjet_is]
    rfl

lemma jac_chart (hs : HasDerivAt s u (z 0)) :
    jacmat (chart s) z = (s (z 0)).Xjet u (sp z) :=
  (congrArg (jacmat (chart s)) (tx_sp z).symm).trans (jac_chart_tx hs (sp z))

lemma jac_unchart (hs : HasDerivAt s u (z 0)) (ho : (s (z 0)).OK) :
    jacmat (unchart s) (chart s z) = ((s (z 0)).Xjet u (sp z))⁻¹ := by
  have e : unchart s ∘ chart s =ᶠ[𝓝 z] id :=
    ((time_d (z := z)).continuousAt.eventually (hs.continuousAt.eventually ho.eventually)).mono
      fun w hw => unchart_chart (z := w) hw
  rw [← jac_chart hs]
  symm
  apply Matrix.inv_eq_left_inv
  rw [← jacmat_comp (diff_unchart hs.differentiableAt ho)
    (diff_chart hs.differentiableAt), e.jacmat_eq, jacmat_id]

end Spacetime

/-! ### Testing smoothness of slots by evaluation

A family of slots is smooth iff its chart at each point and its spin
are smooth. We use fixed-node interpolation of the polynomial. -/

namespace Slot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : E → Slot a} {z : E}

lemma cd_of_components (hp : ∀ θ, ContDiffAt ℝ k (fun w => (b w).P θ) z)
    (hc : ContDiffAt ℝ k (fun w => (b w).c) z)
    (hb : ContDiffAt ℝ k (fun w => (b w).B) z)
    (ha : ContDiffAt ℝ k (fun w => (b w).A) z)
    (hs : ContDiffAt ℝ k (fun w => (b w).spin) z) :
    ContDiffAt ℝ k b z := by
  refine contDiffAt_pi.mpr ?_
  intro p
  cases p with
  | ang s =>
    have e (w : E) : b w (.ang s) = _ :=
      ((b w).coeff_P s).symm.trans ((b w).poly_P.coeff_eq_sum s)
    simp only [e]
    exact ContDiffAt.sum (fun _ _ => contDiffAt_const.fun_smul (hp _))
  | scale => exact hc
  | move i => exact contDiffAt_pi.mp hb i
  | mat i j => exact contDiffAt_matrix.mp ha i j
  | spin => exact hs

lemma cd_of_X (hx : ∀ x, ContDiffAt ℝ k (fun w => (b w).X x) z)
    (hs : ContDiffAt ℝ k (fun w => (b w).spin) z) :
    ContDiffAt ℝ k b z := by
  have hp (θ : V 2) : ContDiffAt ℝ k (fun w => (b w).P θ) z := by
    simpa [X_v] using contDiffAt_pi.mp (hx (tx 0 θ)) 0
  have hy (θ : V 2) : ContDiffAt ℝ k (fun w => (b w).y θ) z := by
    simpa using (hx (tx 0 θ)).sp
  have hb : ContDiffAt ℝ k (fun w => (b w).B) z := by simpa using hy 0
  refine cd_of_components hp ?_ hb ?_ hs
  · simpa [X_v] using (contDiffAt_pi.mp (hx (tx 1 0)) 0).sub (hp 0)
  · refine contDiffAt_matrix.mpr fun i j => ?_
    simpa [y, Matrix.mulVec] using contDiffAt_pi.mp ((hy (Pi.single j 1)).sub hb) i

/-! ### Precomposition -/

variable (s w : Slot a)

@[simp] lemma pre_c : (s.pre w).c = w.c / s.c := rfl
@[simp] lemma pre_B : (s.pre w).B = s.A⁻¹ *ᵥ w.B := rfl
@[simp] lemma pre_A : (s.pre w).A = s.A⁻¹ * w.A := rfl
@[simp] lemma pre_spin : (s.pre w).spin = w.spin := rfl

lemma pre_y (η : V 2) :
    (s.pre w).y η = s.A⁻¹ *ᵥ w.y η := by
  rw [y, pre_B, pre_A, y, Matrix.mulVec_add, Matrix.mulVec_mulVec]

lemma poly_q (ha : 1 ≤ a) : Taylor.IsPoly (a - 1) s.q := by
  have hp : Taylor.IsPoly (a - 1 + 1) s.P := (Nat.sub_add_cancel ha).symm ▸ s.poly_P
  have hg : Taylor.IsPoly (a - 1) (grad s.P) :=
    Taylor.IsPolyOn.pi (fun i => hp.pd i)
  exact (hg.clm ((s.A⁻¹ᵀ).mulVecLin.toContinuousLinearMap)).neg

lemma pre_P (ha : 1 ≤ a) :
    (s.pre w).P = fun η => (w.P η + s.q η ⬝ᵥ w.y η) / s.c := by
  have hi (i : Fin 2) := Taylor.IsPoly.mul ((s.poly_q ha).apply i) (w.poly_y.apply i)
  simp only [Nat.sub_add_cancel ha] at hi
  have hp : Taylor.IsPoly a (fun η => s.q η ⬝ᵥ w.y η) :=
    Taylor.IsPolyOn.sum (fun i _ => hi i)
  apply P_mk_of_isPoly
  simp only [div_eq_inv_mul]
  exact (w.poly_P.add hp).const_smul _

variable {s}

lemma OK.DX_mul_pre {s : Slot a} (hs : s.OK) (ha : 1 ≤ a) (w : Slot a) (x : V 3) :
    s.DX x *ᵥ (s.pre w).X x = w.X x := by
  rw [DX_mulVec, sp_X, X_v, pre_y, pre_P _ _ ha, pre_c]
  have h : s.A *ᵥ s.A⁻¹ *ᵥ w.y (sp x) = w.y (sp x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hs.unit_det, Matrix.one_mulVec]
  have h' := hs.q_dot (sp x) (s.A⁻¹ *ᵥ w.y (sp x))
  rw [h] at h'
  dsimp only
  rw [h', h, mul_add, mul_div_cancel₀ _ hs.c_pos.ne',
    ← mul_assoc, mul_div_cancel₀ _ hs.c_pos.ne', ← add_assoc, add_comm (w.P _),
    ← add_assoc, add_neg_cancel, zero_add]
  rfl

lemma OK.pre_X {s : Slot a} (hs : s.OK) (ha : 1 ≤ a) (w : Slot a) (x : V 3) :
    (s.pre w).X x = (s.DX x)⁻¹ *ᵥ w.X x := by
  rw [← hs.DX_mul_pre ha w, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (hs.unit_DX x), Matrix.one_mulVec]

lemma OK.lin_pre (hs : s.OK) (ha : 1 ≤ a) : IsLinearMap ℝ s.pre := by
  constructor
  · intro u v
    refine ext_X (funext fun x => ?_) rfl
    rw [(lin_X x).map_add, hs.pre_X ha, hs.pre_X ha, hs.pre_X ha,
      (lin_X x).map_add, Matrix.mulVec_add]
  · intro c u
    refine ext_X (funext fun x => ?_) rfl
    rw [(lin_X x).map_smul, hs.pre_X ha, hs.pre_X ha, (lin_X x).map_smul, Matrix.mulVec_smul]

lemma OK.pre_bijective (hs : s.OK) (ha : 1 ≤ a) : Function.Bijective s.pre := by
  have h : Function.Injective s.pre := by
    intro u v huv
    refine ext_X (funext fun x => ?_) (by simpa using congrArg spin huv)
    rw [← hs.DX_mul_pre ha u, ← hs.DX_mul_pre ha v, huv]
  exact ⟨h, LinearMap.surjective_of_injective (f := (hs.lin_pre ha).mk' _) h⟩

lemma cd_pre {v : E → Slot a} (ha : 1 ≤ a) (hb : ContDiffAt ℝ k b z)
    (hv : ContDiffAt ℝ k v z) (ho : (b z).OK) :
    ContDiffAt ℝ k (fun w => (b w).pre (v w)) z := by
  apply cd_of_X
  · intro x
    have h := (cd_DX hb (contDiffAt_const (c := x))).matrix_inv (ho.det_DX_pos x).ne'
    apply (h.matrix_mulVec (cd_X hv (contDiffAt_const (c := x)))).congr_of_eventuallyEq
    exact (hb.continuousAt.eventually ho.eventually).mono fun w hw => hw.pre_X ha (v w) x
  · simp only [pre_spin]
    exact contDiff_spin.comp_contDiffAt z hv

/-! ### Dilation action -/

variable (s) (d : Rates)

@[simp] lemma dilate_c : (s.dilate d).c = s.c * d.κ := rfl
@[simp] lemma dilate_B : (s.dilate d).B = s.B := rfl
@[simp] lemma dilate_A : (s.dilate d).A = s.A * Matrix.diagonal d.b := rfl
@[simp] lemma dilate_spin : (s.dilate d).spin = s.spin + d.ω := rfl

lemma dilate_P : (s.dilate d).P = fun θ => s.P (d.b * θ) :=
  P_mk_of_isPoly _ _ _ _ (s.poly_P.diag d.b)

lemma dilate_y (η : V 2) : (s.dilate d).y η = s.y (d.b * η) := by
  rw [y, dilate_B, dilate_A, ← Matrix.mulVec_mulVec]
  have e : Matrix.diagonal d.b *ᵥ η = d.b * η := by
    funext i; exact Matrix.mulVec_diagonal ..
  rw [e]; rfl

lemma dilate_X (x : V 3) : (s.dilate d).X x = s.X (d.speed * x) := by
  rw [X, dilate_y, dilate_c, mul_assoc, dilate_P, X]
  have e : sp (d.speed * x) = d.b * sp x := rfl
  rw [e]
  rfl

lemma cd_dilate {d : E → Rates} (hb : ContDiffAt ℝ k b z) (hd : ContDiffAt ℝ k d z) :
    ContDiffAt ℝ k (fun w => (b w).dilate (d w)) z := by
  apply cd_of_X
  · intro x
    simp only [dilate_X]
    have hg := contDiffAt_pi.mp (Rates.contDiff_speed.comp_contDiffAt z hd)
    exact cd_X hb (contDiffAt_pi.mpr fun i => (hg i).mul contDiffAt_const)
  · simp only [dilate_spin]
    exact (contDiff_spin.comp_contDiffAt z hb).add (Rates.contDiff_ω.comp_contDiffAt z hd)

lemma dilate_unit : s.dilate unitNorms = s := by
  have e : unitNorms.speed = 1 :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  exact ext_X (funext fun x => by rw [dilate_X, e, one_mul]) (add_zero _)

variable {s d}

lemma OK.dilate (hs : s.OK) (hd : d.normsOK) : (s.dilate d).OK := by
  have h0 : 0 < d.κ := hd 0
  have hb (i : Fin 2) : 0 < d.b i := hd i.succ
  refine ⟨mul_pos hs.c_pos h0, ?_⟩
  rw [dilate_A]
  constructor
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_pos hs.positive.det (Finset.prod_pos fun i _ => hb i)
  · intro i
    rw [Matrix.mul_diagonal]
    exact mul_pos (hs.positive.diag i) (hb i)

end Slot

lemma unitNorms_OK : unitNorms.normsOK :=
  fun i => Fin.cases zero_lt_one (fun _ => zero_lt_one) i

namespace Rates

/-- Composition and quotient as normalizers. -/
def combine (d e : Rates) : Rates := (d.κ * e.κ, d.b * e.b, d.ω + e.ω)
def ratio (d e : Rates) : Rates := (d.κ / e.κ, d.b / e.b, d.ω - e.ω)

lemma speed_combine (d e : Rates) : (combine d e).speed = d.speed * e.speed :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

lemma speed_ratio (d e : Rates) : (ratio d e).speed = d.speed / e.speed :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

lemma ext_speed {d e : Rates} (h : d.speed = e.speed) (hw : d.ω = e.ω) : d = e :=
  Rates.ext (congrFun h 0) (funext fun i => congrFun h i.succ) hw

lemma normsOK.combine {d e : Rates} (hd : d.normsOK) (he : e.normsOK) : (d.combine e).normsOK :=
  fun i => by rw [speed_combine]; exact mul_pos (hd i) (he i)

lemma normsOK.ratio {d e : Rates} (hd : d.normsOK) (he : e.normsOK) : (d.ratio e).normsOK :=
  fun i => by rw [speed_ratio]; exact div_pos (hd i) (he i)

lemma normsOK.combine_ratio {d : Rates} (hd : d.normsOK) (e : Rates) :
    d.combine (e.ratio d) = e := by
  refine ext_speed ?_ (add_sub_cancel _ _)
  rw [speed_combine, speed_ratio]
  exact funext fun i => mul_div_cancel₀ _ (hd i).ne'

lemma normsOK.eventually {d : Rates} (hd : d.normsOK) : ∀ᶠ e in 𝓝 d, e.normsOK :=
  eventually_all.mpr fun i =>
    ((contDiff_pi.mp (contDiff_speed (k := 0))) i).continuous.continuousAt.eventually
      (lt_mem_nhds (hd i))

end Rates

namespace Slot

lemma norms_dilate (s : Slot a) (d : Rates) :
    (s.dilate d).norms = s.norms.combine d :=
  Rates.ext rfl (funext fun i => Matrix.mul_diagonal d.b s.A i i) rfl

lemma dilate_dilate (s : Slot a) (d e : Rates) :
    (s.dilate d).dilate e = s.dilate (d.combine e) := by
  apply ext_X
  · exact funext fun x => by rw [dilate_X, dilate_X, dilate_X, Rates.speed_combine, mul_assoc]
  · exact add_assoc _ _ _

/-! ### Adjusting only spin -/

def addSpin (s : Slot a) (φ : ℝ) : Slot a :=
  s + Pi.single .spin φ

variable (s : Slot a) (φ : ℝ)

lemma addSpin_apply {i : Mode a} (hi : i ≠ .spin) : s.addSpin φ i = s i := by
  simp [addSpin, hi]

@[simp] lemma addSpin_spin : (s.addSpin φ).spin = s.spin + φ := by
  simp [addSpin, spin]

@[simp] lemma addSpin_c : (s.addSpin φ).c = s.c :=
  addSpin_apply s φ (by simp)

@[simp] lemma addSpin_B : (s.addSpin φ).B = s.B :=
  funext fun _ => addSpin_apply s φ (by simp)

@[simp] lemma addSpin_A : (s.addSpin φ).A = s.A := by
  ext; exact addSpin_apply s φ (by simp)

@[simp] lemma addSpin_P : (s.addSpin φ).P = s.P :=
  congrArg Taylor.unpack (funext fun _ => addSpin_apply s φ (by simp))

@[simp] lemma addSpin_y : (s.addSpin φ).y = s.y := by
  funext; rw [y, addSpin_A, addSpin_B]; rfl

@[simp] lemma addSpin_X : (s.addSpin φ).X = s.X := by
  funext; rw [X, addSpin_P, addSpin_c, addSpin_y]; rfl

@[simp] lemma addSpin_q : (s.addSpin φ).q = s.q := by
  funext; rw [q, addSpin_A, addSpin_P]; rfl

@[simp] lemma addSpin_slope : (s.addSpin φ).slope = s.slope :=
  congrFun (s.addSpin_q φ) 0

@[simp] lemma addSpin_pt : (s.addSpin φ).pt = s.pt := by
  funext; rw [pt, addSpin_X]; rfl

lemma eq_addSpin {s u : Slot a} (h : u.X = s.X) : u = s.addSpin (u.spin - s.spin) :=
  ext_X (by rwa [addSpin_X]) (by rw [addSpin_spin, add_sub_cancel])

lemma OK.addSpin {s : Slot a} (hs : s.OK) (φ : ℝ) : (s.addSpin φ).OK :=
  ⟨by rw [addSpin_c]; exact hs.c_pos, by rw [addSpin_A]; exact hs.positive⟩

lemma lin_spinStep : IsLinearMap ℝ (fun x : ℝ => (Pi.single .spin x : Slot a)) :=
  ⟨fun _ _ => Pi.single_add .., fun _ _ => Pi.single_smul ..⟩

lemma hasDerivAt_addSpin {s : ℝ → Slot a} {u : Slot a} {f : ℝ → ℝ} {v t : ℝ}
    (hs : HasDerivAt s u t) (hf : HasDerivAt f v t) :
    HasDerivAt (fun w => (s w).addSpin (f w)) (u.addSpin v) t :=
  hs.add (lin_hasDerivAt lin_spinStep hf)

lemma cd_addSpin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E → Slot a} {f : E → ℝ} {z : E} (hb : ContDiffAt ℝ k b z)
    (hf : ContDiffAt ℝ k f z) :
    ContDiffAt ℝ k (fun w => (b w).addSpin (f w)) z :=
  hb.add ((lin_contDiff lin_spinStep).comp_contDiffAt z hf)

end Slot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
