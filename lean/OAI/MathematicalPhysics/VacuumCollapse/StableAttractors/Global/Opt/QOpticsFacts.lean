module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOptics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Optical coordinate identities

* Coordinates, `Q.projectBasic` and its inverse.
* Outgoing/ingoing null vectors and angular metric positivity.
* Time covectors as combinations of `du` and `dy` with opposite signs,
  including the rectangular `dtCov` (`-dY`) in the physical interior, i.e. at
  `uncY > 0` (as opposed to Scri).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt

set_option autoImplicit false

open Q Filter Topology

variable {x : X 4} {u y : ℝ} {n : X 3}

lemma ret_neg_iff : ret x < 0 ↔ X.tail x ≠ 0 := by
  rw [ret, neg_lt_zero, len_pos]

lemma ret_nonpos (x : X 4) : ret x ≤ 0 := neg_nonpos.mpr (len_nonneg _)

lemma len_dir (hx : ret x < 0) : len (dir x) = 1 :=
  len_ang (ret_neg_iff.mp hx)

lemma dot_dir (hx : ret x < 0) : dir x ⬝ᵥ dir x = 1 :=
  dot_of_mem_shell (len_dir hx)

lemma ret_mul (hx : ret x < 0) : ret x * uncY x = x 0 :=
  mul_div_cancel₀ _ hx.ne

lemma smul_dir (x : X 4) : (-ret x) • dir x = X.tail x := by
  rw [dir, ret, neg_neg, len_smul_ang]

lemma projectBasic_self (hx : ret x < 0) :
    projectBasic (ret x) (uncY x) (dir x) = x := by
  rw [projectBasic, ret_mul hx, smul_dir, X.cons_tail]

lemma ret_projectBasic (hu : u < 0) (hn : len n = 1) : ret (projectBasic u y n) = u := by
  rw [ret, projectBasic, X.tail_cons, len_smul, abs_of_pos (neg_pos.mpr hu), hn, mul_one, neg_neg]

lemma uncY_projectBasic (hu : u < 0) (hn : len n = 1) : uncY (projectBasic u y n) = y := by
  rw [uncY, ret_projectBasic hu hn, projectBasic, X.cons_zero, mul_div_cancel_left₀ _ hu.ne]

lemma dir_projectBasic (hu : u < 0) (hn : len n = 1) : dir (projectBasic u y n) = n := by
  rw [dir, projectBasic, X.tail_cons, ang_smul (neg_pos.mpr hu), ang_of_mem hn]

variable {k : WithTop ℕ∞}

@[fun_prop] lemma contDiff_projectBasic :
    ContDiff ℝ k (fun z : ℝ × ℝ × X 3 => projectBasic z.1 z.2.1 z.2.2) :=
  X.contDiff_cons.comp ((contDiff_fst.mul contDiff_snd.fst).prodMk
    (contDiff_fst.neg.smul contDiff_snd.snd))

@[fun_prop] lemma continuous_ret : Continuous ret :=
  (continuous_len.comp X.continuous_tail).neg

@[fun_prop] lemma contDiffAt_ret (hx : ret x < 0) : ContDiffAt ℝ k ret x :=
  ((contDiffAt_len (ret_neg_iff.mp hx)).comp x X.contDiff_tail.contDiffAt).neg

@[fun_prop] lemma contDiffAt_uncY (hx : ret x < 0) : ContDiffAt ℝ k uncY x :=
  ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt).div (contDiffAt_ret hx) hx.ne

@[fun_prop] lemma contDiffAt_dir (hx : ret x < 0) : ContDiffAt ℝ k dir x :=
  (contDiffAt_ang (ret_neg_iff.mp hx)).comp x X.contDiff_tail.contDiffAt

@[fun_prop] lemma differentiableAt_ret (hx : ret x < 0) : DifferentiableAt ℝ ret x :=
  (contDiffAt_ret (k := 1) hx).differentiableAt one_ne_zero

@[fun_prop] lemma differentiableAt_uncY (hx : ret x < 0) : DifferentiableAt ℝ uncY x :=
  (contDiffAt_uncY (k := 1) hx).differentiableAt one_ne_zero

@[fun_prop] lemma differentiableAt_dir (hx : ret x < 0) : DifferentiableAt ℝ dir x :=
  (contDiffAt_dir (k := 1) hx).differentiableAt one_ne_zero

@[fun_prop] lemma contDiffAt_L (hx : ret x < 0) : ContDiffAt ℝ k L x :=
  X.contDiff_cons.contDiffAt.comp x ((contDiffAt_ret hx).neg.prodMk contDiffAt_const)

@[fun_prop] lemma contDiffAt_U (hx : ret x < 0) : ContDiffAt ℝ k U x :=
  X.contDiff_cons.contDiffAt.comp x ((contDiffAt_uncY hx).prodMk (contDiffAt_dir hx).neg)

@[fun_prop] lemma contDiffAt_A {z : X 4 × X 3} (hx : ret z.1 < 0) :
    ContDiffAt ℝ k (fun z => A z.1 z.2) z :=
  X.contDiff_cons.contDiffAt.comp z (contDiffAt_const.prodMk
    (((contDiffAt_ret hx).comp z contDiffAt_fst).neg.smul contDiffAt_snd))

@[fun_prop] lemma contDiffAt_du (hx : ret x < 0) : ContDiffAt ℝ k du x :=
  contDiffAt_pi.mpr fun _ => ((contDiffAt_ret hx).fderiv_right le_rfl).clm_apply contDiffAt_const

@[fun_prop] lemma contDiffAt_dy (hx : ret x < 0) : ContDiffAt ℝ k dy x :=
  contDiffAt_pi.mpr fun _ => ((contDiffAt_uncY hx).fderiv_right le_rfl).clm_apply contDiffAt_const

@[fun_prop] lemma contDiffAt_τ (hx : ret x < 0) : ContDiffAt ℝ k τ x :=
  (contDiffAt_du hx).sub (contDiffAt_dy hx)

lemma ev_ret_neg (hx : ret x < 0) : ∀ᶠ z in 𝓝 x, ret z < 0 :=
  continuous_ret.continuousAt.eventually (gt_mem_nhds hx)

/-! ## Tangent frame -/

/-- Pushforward formula for a map into spacetime given in optical coordinates. Even a
formal variation of the direction (not tangent to the sphere) works. -/
lemma fderiv_projectBasic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : E → ℝ} {d : E → X 3} {z : E}
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z)
    (hd : DifferentiableAt ℝ d z) (hu : s z < 0) (hn : len (d z) = 1)
    (hx : projectBasic (s z) (t z) (d z) = x) (v : E) :
    fderiv ℝ (fun z => projectBasic (s z) (t z) (d z)) z v =
      -(fderiv ℝ t z v) • L x + fderiv ℝ s z v • U x + A x (fderiv ℝ d z v) := by
  subst x
  rw [L, U, A, ret_projectBasic hu hn, uncY_projectBasic hu hn, dir_projectBasic hu hn]
  have h := (X.consEquiv 3).toContinuousLinearEquiv.hasFDerivAt.comp z
    ((hs.hasFDerivAt.smul ht.hasFDerivAt).prodMk (hs.hasFDerivAt.neg.smul hd.hasFDerivAt))
  calc
    _ = X.cons (s z * fderiv ℝ t z v + fderiv ℝ s z v * t z)
        ((-s z) • fderiv ℝ d z v + (-fderiv ℝ s z v) • d z) :=
      DFunLike.congr_fun h.fderiv v
    _ = _ := by
      rw [← X.cons_smul, ← X.cons_smul, ← X.cons_add, ← X.cons_add, smul_zero, zero_add,
        neg_mul_neg, add_zero, mul_comm (s z), smul_neg, neg_smul (fderiv ℝ s z v)]
      exact congrArg _ (add_comm ..)

lemma fderiv_ret (x v : X 4) : fderiv ℝ ret x v = du x ⬝ᵥ v :=
  (fderiv_eq_sum ..).trans (dotProduct_comm v (du x))

lemma fderiv_uncY (x v : X 4) : fderiv ℝ uncY x v = dy x ⬝ᵥ v :=
  (fderiv_eq_sum ..).trans (dotProduct_comm v (dy x))

/-- Coordinate decomposition of a vector. -/
lemma decomp (hx : ret x < 0) (v : X 4) :
    -(dy x ⬝ᵥ v) • L x + (du x ⬝ᵥ v) • U x + A x (fderiv ℝ dir x v) = v := by
  have e : (fun z => projectBasic (ret z) (uncY z) (dir z)) =ᶠ[𝓝 x] id :=
    (ev_ret_neg hx).mono fun _ => projectBasic_self
  rw [← fderiv_uncY, ← fderiv_ret,
    ← fderiv_projectBasic (differentiableAt_ret hx) (differentiableAt_uncY hx)
      (differentiableAt_dir hx) hx (len_dir hx) (projectBasic_self hx),
    e.fderiv_eq, fderiv_id]
  rfl

lemma vector_ext (hx : ret x < 0) {v w : X 4} (hy : dy x ⬝ᵥ v = dy x ⬝ᵥ w)
    (hu : du x ⬝ᵥ v = du x ⬝ᵥ w)
    (hd : fderiv ℝ dir x v = fderiv ℝ dir x w) : v = w :=
  (decomp hx v).symm.trans (by rw [hy, hu, hd]; exact decomp hx w)

lemma tangent_dir (hx : ret x < 0) (v : X 4) : dir x ⬝ᵥ fderiv ℝ dir x v = 0 :=
  shell_fderiv_tan (differentiableAt_dir hx) ((ev_ret_neg hx).mono fun _ => len_dir) v

lemma dy_dot (hx : ret x < 0) (v : X 4) :
    ret x * (dy x ⬝ᵥ v) + uncY x * (du x ⬝ᵥ v) = v 0 := by
  rw [mul_comm (ret x), mul_comm (uncY x)]
  simpa only [L, U, A, Pi.add_apply, Pi.smul_apply, X.cons_zero, smul_eq_mul,
    neg_mul_neg, add_zero] using congrFun (decomp hx v) 0

lemma fderiv_dir_aux (hx : ret x < 0) (v : X 4) :
    (-ret x) • fderiv ℝ dir x v + (du x ⬝ᵥ v) • -dir x = X.tail v := by
  rw [add_comm]
  simpa only [L, U, A, X.tail_add, X.tail_smul, X.tail_cons, smul_zero, zero_add]
    using congrArg X.tail (decomp hx v)

lemma du_dot (hx : ret x < 0) (v : X 4) : du x ⬝ᵥ v = -(dir x ⬝ᵥ X.tail v) := by
  rw [← fderiv_dir_aux hx, dotProduct_add, dotProduct_smul, dotProduct_smul,
    tangent_dir hx, smul_zero, zero_add, dotProduct_neg, dot_dir hx,
    smul_eq_mul, mul_neg_one, neg_neg]

lemma dt_eq (hx : ret x < 0) : dtCov = uncY x • du x + ret x • dy x := by
  refine dotProduct_eq _ _ fun v => ?_
  rw [dtCov, single_dotProduct, one_mul, add_dotProduct, smul_dotProduct,
    smul_dotProduct]
  exact (dy_dot hx v).symm.trans (add_comm ..)

lemma du_L (hx : ret x < 0) : du x ⬝ᵥ L x = 0 := by
  rw [du_dot hx, L, X.tail_cons, dotProduct_zero, neg_zero]

lemma dy_L (hx : ret x < 0) : dy x ⬝ᵥ L x = -1 := by
  have h := dy_dot hx (L x)
  rw [du_L hx, mul_zero, add_zero, L, X.cons_zero] at h
  exact mul_left_cancel₀ hx.ne (h.trans (mul_neg_one _).symm)

lemma dir_L (hx : ret x < 0) : fderiv ℝ dir x (L x) = 0 := by
  have h := fderiv_dir_aux hx (L x)
  rw [du_L hx, zero_smul, add_zero, L, X.tail_cons] at h
  exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hx.ne)

lemma du_U (hx : ret x < 0) : du x ⬝ᵥ U x = 1 := by
  rw [du_dot hx, U, X.tail_cons, dotProduct_neg, neg_neg, dot_dir hx]

lemma dy_U (hx : ret x < 0) : dy x ⬝ᵥ U x = 0 := by
  have h := dy_dot hx (U x)
  rw [du_U hx, mul_one, U, X.cons_zero, add_eq_right] at h
  exact (mul_eq_zero.mp h).resolve_left hx.ne

lemma dir_U (hx : ret x < 0) : fderiv ℝ dir x (U x) = 0 := by
  have h := fderiv_dir_aux hx (U x)
  rw [du_U hx, one_smul, U, X.tail_cons, add_eq_right] at h
  exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hx.ne)

lemma du_A (hx : ret x < 0) (hn : dir x ⬝ᵥ n = 0) : du x ⬝ᵥ A x n = 0 := by
  rw [du_dot hx, A, X.tail_cons, dotProduct_smul, hn, smul_zero, neg_zero]

lemma dy_A (hx : ret x < 0) (hn : dir x ⬝ᵥ n = 0) : dy x ⬝ᵥ A x n = 0 := by
  have h := dy_dot hx (A x n)
  rw [du_A hx hn, mul_zero, add_zero, A, X.cons_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hx.ne

lemma dir_A (hx : ret x < 0) (hn : dir x ⬝ᵥ n = 0) : fderiv ℝ dir x (A x n) = n := by
  have h := fderiv_dir_aux hx (A x n)
  rw [du_A hx hn, zero_smul, add_zero, A, X.tail_cons] at h
  exact smul_right_injective _ (neg_ne_zero.mpr hx.ne) h

@[simp] lemma A_zero (x : X 4) : A x 0 = 0 := by
  rw [A, smul_zero, X.cons_zero_zero]

lemma A_add (x : X 4) (v w : X 3) : A x (v+w) = A x v + A x w := by
  unfold A; rw [smul_add, ← X.cons_add, add_zero]

lemma A_smul (x : X 4) (a : ℝ) (v : X 3) : A x (a • v) = a • A x v := by
  unfold A; rw [← X.cons_smul, mul_zero, smul_comm a]

lemma A_injective (hx : ret x < 0) : Function.Injective (A x) := by
  intro _ _ h
  have := congrArg X.tail h
  rw [A, A, X.tail_cons, X.tail_cons] at this
  exact smul_right_injective _ (neg_ne_zero.mpr hx.ne) this

/-! ## Consequences of the metric form -/

variable {g : Mat 4}

lemma f_smul (a : ℝ) : f x (a • g) = a * f x g := by
  rw [f, f, Mat.smul_bil, smul_eq_mul, mul_neg]

lemma N_smul (a : ℝ) : N x (a • g) = a⁻¹ • N x g := by
  rw [N, N, Mat.inv_smul, Mat.smul_mv]

namespace Form

variable (h : Form x g)
include h

lemma N_flat : g.mv (N x g) = dy x :=
  Mat.mv_inv_mv h.lorentz.det _

lemma N_bil (v : X 4) : g.bil (N x g) v = dy x ⬝ᵥ v :=
  h.lorentz.isMetric.bil_inv_mv_left ..

lemma L_bil (v : X 4) : g.bil (L x) v = -f x g * (du x ⬝ᵥ v) := by
  rw [h.lorentz.symm.bil, Mat.bil_eq_dot, h.L_flat, dotProduct_smul, dotProduct_comm v,
    smul_eq_mul]

lemma N_L : g.bil (N x g) (L x) = -1 := by rw [h.N_bil, dy_L h.ret_neg]

lemma L_L : g.bil (L x) (L x) = 0 := by rw [h.L_bil, du_L h.ret_neg, mul_zero]

lemma N_N : g.bil (N x g) (N x g) = 0 := by rw [h.N_bil, h.null]

lemma du_N : du x ⬝ᵥ N x g = (f x g)⁻¹ := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr h.f_pos.ne')
  rw [← h.L_bil, h.lorentz.symm.bil, h.N_L, neg_mul, mul_inv_cancel₀ h.f_pos.ne']

lemma L_A (hn : dir x ⬝ᵥ n = 0) : g.bil (L x) (A x n) = 0 := by
  rw [h.L_bil, du_A h.ret_neg hn, mul_zero]

lemma N_A (hn : dir x ⬝ᵥ n = 0) : g.bil (N x g) (A x n) = 0 := by
  rw [h.N_bil, dy_A h.ret_neg hn]

lemma raise_du : g.inv.mv (du x) = (-(f x g)⁻¹) • L x := by
  apply Mat.mv_injective h.lorentz.det
  rw [Mat.mv_inv_mv h.lorentz.det, Mat.mv_smul, h.L_flat, smul_smul, neg_mul_neg,
    inv_mul_cancel₀ h.f_pos.ne', one_smul]

lemma du_null : g.inv.bil (du x) (du x) = 0 := by
  rw [Mat.bil_eq_dot, h.raise_du, dotProduct_smul, du_L h.ret_neg, smul_zero]

lemma dy_null : g.inv.bil (dy x) (dy x) = 0 := (Mat.bil_eq_dot ..).trans h.null

lemma du_dy : g.inv.bil (du x) (dy x) = (f x g)⁻¹ := (Mat.bil_eq_dot ..).trans h.du_N

lemma oriented : Oriented g (τ x) := by
  refine ⟨h.lorentz, ?_⟩
  rw [τ, Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_sub_right,
    h.du_null, h.dy_null, h.lorentz.symm.inv.bil (dy x), h.du_dy, sub_zero, zero_sub]
  exact sub_neg.mpr ((neg_neg_of_pos (inv_pos.mpr h.f_pos)).trans (inv_pos.mpr h.f_pos))

lemma lightlike_L : Lightlike g (τ x) (L x) := by
  refine ⟨h.L_L, ?_⟩
  rw [τ, sub_dotProduct, du_L h.ret_neg, dy_L h.ret_neg, zero_sub, neg_neg]
  exact zero_lt_one

lemma lightlike_N : Lightlike g (τ x) (N x g) := by
  refine ⟨h.N_N, ?_⟩
  rw [τ, sub_dotProduct, h.du_N, h.null, sub_zero]
  exact inv_pos.mpr h.f_pos

lemma du_nonneg {v : X 4} (hv : Future g (τ x) v) : 0 ≤ du x ⬝ᵥ v := by
  have := h.oriented.bil_nonpos h.lightlike_L.future hv
  rw [h.L_bil, neg_mul, neg_nonpos] at this
  exact nonneg_of_mul_nonneg_right this h.f_pos

lemma dy_nonpos {v : X 4} (hv : Future g (τ x) v) : dy x ⬝ᵥ v ≤ 0 :=
  h.N_bil v ▸ h.oriented.bil_nonpos h.lightlike_N.future hv

lemma isTime {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    IsTime g (τ x) (a • du x + b • dy x) := by
  refine h.oriented.isTime_iff.mpr (fun v hv hne => ?_)
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rcases (h.du_nonneg hv).eq_or_lt with e | e
  · have := h.oriented.dot_pos hv hne
    rw [τ, sub_dotProduct, ← e, sub_pos] at this
    rw [← e, mul_zero, zero_add]
    exact mul_pos_of_neg_of_neg hb this
  · exact add_pos_of_pos_of_nonneg (mul_pos ha e)
      (mul_nonneg_of_nonpos_of_nonpos hb.le (h.dy_nonpos hv))

lemma dt_isTime (hy : 0 < uncY x) : IsTime g (τ x) dtCov :=
  dt_eq h.ret_neg ▸ h.isTime hy h.ret_neg

lemma temporal (hy : 0 < uncY x) : Temporal g :=
  h.oriented.oriented (h.dt_isTime hy)

lemma sect_pos (hn : dir x ⬝ᵥ n = 0) (hn' : n ≠ 0) : 0 < sect x g n n := by
  have hA : A x n ≠ 0 := A_zero x ▸ (A_injective h.ret_neg).ne hn'
  apply h.oriented.pos hA
  rw [τ, sub_dotProduct, du_A h.ret_neg hn, dy_A h.ret_neg hn, sub_zero]

lemma smul {a : ℝ} (ha : 0 < a) : Form x (a • g) where
  ret_neg := h.ret_neg
  lorentz := h.lorentz.smul ha
  f_pos := f_smul a ▸ mul_pos ha h.f_pos
  null := by rw [N_smul, dotProduct_smul, h.null, smul_zero]
  L_flat := by rw [Mat.smul_mv, h.L_flat, f_smul, smul_smul, mul_neg]

end Form

lemma Form.phys {h : X 4 → Mat 4} (hx : Form x (h x)) (hy : 0 < uncY x) : Form x (phys h x) :=
  hx.smul (pow_pos (inv_pos.mpr hy) _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt
