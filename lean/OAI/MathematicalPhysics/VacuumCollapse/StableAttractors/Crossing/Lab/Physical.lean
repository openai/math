module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Input
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Tests
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Half-density transport on the model space

Propagate tests to the past or future (`push`). Prove regularity,
transport equation, change of variables for L², the radial derivative
identity (including the required Jacobian scaling), then exponential
bounds after many periods, on slow/fast tests. Also basic analysis of
the slow-normalized transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Cyl ER Wave Wave.HF
open scoped Matrix.Norms.Elementwise Accelerate DiffRules

open scoped Est
variable (m : Lab) (s t v : ℝ) {x : X 3}

/-- Slow projection at time t. -/
def projAt (t : ℝ) (x : X 3) : EndR := m.A t (m.lift t x)

lemma projAt_zero : m.projAt 0 = m.P := rfl

lemma past_succ (n : ℕ) : m.past (n+1) = m.past n - m.L := by
  rw [past, past, Nat.cast_add, Nat.cast_one]; ring

lemma per_past {E : Type} {f : ℝ → E} (h : Function.Periodic f m.L) (n : ℕ) :
    f (m.past n) = f 0 := by
  simpa [past, sub_eq_add_neg] using (h.nsmul n).sub_eq 0

lemma per_past₂ {E : Type} {f : ℝ → ℝ → E}
    (h : ∀ s t, f (s + m.L) (t + m.L) = f s t) (n : ℕ) :
    f (s + m.past n) (t + m.past n) = f s t := by
  have hp : Function.Periodic (fun u => f (s+u) (t+u)) m.L :=
    fun u => by simp [← add_assoc, h]
  simpa using m.per_past hp n

lemma split_lift (hx : x ≠ 0) :
    SplitAt m.T.wave m.T.metric true m.L (-1) m.split.choose m.A t (m.lift t x) :=
  m.split.choose_spec.at_trap _ _ (m.trapped_lift t hx)

lemma projAt_past (n : ℕ) (hx : x ≠ 0) : m.projAt (m.past n) x = m.P x := by
  refine m.per_past (f := fun t => m.projAt t x) (fun t => ?_) n
  simp only [projAt, m.lift_add, (m.split_lift t hx).shift]

lemma proj_cont (hx : x ≠ 0) : ContinuousAt m.P x := by
  have h : ContinuousAt (fun x => ((0:ℝ), m.lift 0 x)) x :=
    (show CAt 1 _ _ by est).continuousAt
  exact (m.split.choose_spec.cont _ (m.trapped_lift 0 hx)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h, (eventually_ne_nhds hx).mono fun _ hy => m.trapped_lift _ hy⟩)

lemma proj_ang (x) : m.P (ang x) = m.P x := by simp [P, m.lift_ang]

lemma proj_sq (hx : x ≠ 0) : m.P x * m.P x = m.P x := by exact (m.split_lift 0 hx).idem

lemma U_proj (hx : x ≠ 0) :
    m.U s t x * m.projAt s x = m.projAt t (m.turn s t x) * m.U s t x := by
  have h := (m.split_lift s hx).transport m.c.r t
  rwa [m.traj_lift s t hx, (m.split_lift t (m.turn_ne s t hx)).dil _ (m.ratio_pos s t hx)] at h

/-- Expected amplification on the slow bundle. -/
def surge (s t : ℝ) (x : X 3) : ℝ :=
  Real.exp (t-s) * m.ratio s t x ^ ((m.c.r:ℝ) - 1/2)

/-- Transport normalized to have slow modes of size one. -/
def normU (s t : ℝ) (x : X 3) : EndR :=
  (m.surge s t x)⁻¹ • m.U s t x

lemma surge_pos (hx : x ≠ 0) : 0 < m.surge s t x := by
  have := m.ratio_pos s t hx
  unfold surge; positivity

lemma surge_trans (hx : x ≠ 0) :
    m.surge t v (m.turn s t x) * m.surge s t x = m.surge s v x := by
  unfold surge
  rw [mul_comm, mul_mul_mul_comm, ← Real.exp_add,
    ← Real.mul_rpow (m.ratio_pos s t hx).le (m.ratio_pos t v (m.turn_ne s t hx)).le,
    m.ratio_trans s t v hx, show t-s + (v-t) = v-s by ring]

lemma surge_self (hx : x ≠ 0) : m.surge t t x = 1 := by
  simp [surge, m.ratio_self t hx]

lemma norm_self (hx : x ≠ 0) : m.normU t t x = 1 := by
  simp [normU, m.surge_self t hx, m.U_self t hx]

lemma norm_trans (hx : x ≠ 0) :
    m.normU t v (m.turn s t x) * m.normU s t x = m.normU s v x := by
  unfold normU
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_inv, m.surge_trans s t v hx, m.U_trans s t v hx]

lemma norm_ang (x) : m.normU s t (ang x) = m.normU s t x := by
  simp [normU, surge, m.U_ang, m.ratio_ang]

lemma norm_shift (n : ℕ) (hx : x ≠ 0) :
    m.normU (s + m.past n) (t + m.past n) x = m.normU s t x := by
  refine m.per_past₂ s t (f := fun s t => m.normU s t x) (fun s t => ?_) n
  simp [normU, surge, m.U_add s t hx, m.ratio_add s t hx]

lemma norm_reg (hx : x ≠ 0) : CAt 1 (m.normU s t) x := by
  refine (ContDiffAt.inv ?_ (m.surge_pos s t hx).ne').smul (show CAt 1 _ _ by est)
  unfold surge
  exact contDiffAt_const.mul ((show CAt 1 _ _ by est).rpow contDiffAt_const (m.ratio_pos s t hx).ne')

lemma norm_proj (hx : x ≠ 0) :
    m.normU s t x * m.projAt s x = m.projAt t (m.turn s t x) * m.normU s t x := by
  unfold normU
  rw [smul_mul_assoc, m.U_proj s t hx, mul_smul_comm]

lemma norm_est :
    ∃ C > (0:ℝ), ∀ s t x, x ≠ 0 →
      ‖m.normU s t x * m.projAt s x‖ ≤ C ∧ (s ≤ t →
        ‖m.normU s t x * (1 - m.projAt s x)‖ ≤ C * Real.exp (-30*(t-s)) ∧
        ‖m.normU s t x‖ ≤ C) := by
  obtain ⟨C, hC⟩ := m.split
  refine ⟨C+C, add_pos hC.pos hC.pos, fun s t x hx => ?_⟩
  have ht := hC.at_trap _ _ (m.trapped_lift s hx)
  have he : gain (-1) m.q true m.c.r s t (m.lift s x) = m.surge s t x := by
    simp [gain, surge, ratio, m.freq_lift s hx]
  have hn (A) : ‖m.normU s t x * A‖ =
      (m.surge s t x)⁻¹ * ‖m.U s t x * A‖ := by
    rw [normU, smul_mul_assoc, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (m.surge_pos s t hx).le)]
  have hCC := le_add_of_nonneg_right (a := C) hC.pos.le
  have slow : ‖m.normU s t x * m.projAt s x‖ ≤ C := by
    rw [hn, inv_mul_le_iff₀ (m.surge_pos s t hx), mul_comm, ← he]
    exact ht.weak _ _
  refine ⟨slow.trans hCC, fun hst => ?_⟩
  have fast : ‖m.normU s t x * (1 - m.projAt s x)‖ ≤ C * Real.exp (-30*(t-s)) := by
    rw [hn, inv_mul_le_iff₀ (m.surge_pos s t hx), ← mul_assoc, mul_comm _ C, ← he]
    exact ht.fast _ _ hst
  refine ⟨fast.trans (by gcongr), ?_⟩
  rw [mul_sub, mul_one, norm_sub_rev] at fast
  refine (norm_le_norm_add_norm_sub ..).trans (add_le_add slow (fast.trans ?_))
  exact mul_le_of_le_one_right hC.pos.le (Real.exp_le_one_iff.mpr (by linarith only [hst]))

variable {ψ : Probe}

/-- Matrix action as a bounded bilinear map. -/
def actL : EndR →L[ℝ] Ten ℝ →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap

private lemma proj_test (h : Test ψ) : Test (m.proj ψ) ∧ D (m.proj ψ) = m.proj (D ψ) :=
  h.multiplier (fun _ hx => actL.continuous.continuousAt.comp (m.proj_cont hx)) fun t x => by
    change actL (m.P (Real.exp t • x)) = actL (m.P x)
    rw [← m.proj_ang, ang_smul (Real.exp_pos _), m.proj_ang]

lemma test_proj (h : Test ψ) : Test (m.proj ψ) := (m.proj_test h).1
lemma D_proj (h : Test ψ) : D (m.proj ψ) = m.proj (D ψ) := (m.proj_test h).2

/-! ## Half Jacobian -/

lemma halfJac_comp {f g : X 3 → X 3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) :
    halfJac (g ∘ f) x = halfJac g (f x) * halfJac f x := by
  simp only [halfJac, fderiv_comp _ hg hf, ContinuousLinearMap.det]
  rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul, ← LinearMap.det_comp]
  rfl

lemma halfJac_congr {f g : X 3 → X 3} (h : f =ᶠ[𝓝 x] g) :
    halfJac f x = halfJac g x := by rw [halfJac, halfJac, h.fderiv_eq]

lemma move_diff (hx : x ≠ 0) : DifferentiableAt ℝ (m.move s t) x :=
  (show CAt 1 _ _ by est).differentiableAt (by simp)

lemma jac_trans (hx : x ≠ 0) :
    halfJac (m.move t v) (m.move s t x) * halfJac (m.move s t) x = halfJac (m.move s v) x := by
  rw [← halfJac_comp (m.move_diff _ _ hx) (m.move_diff _ _ (m.move_ne _ _ hx))]
  exact halfJac_congr ((eventually_ne_nhds hx).mono fun _ hy => m.move_trans _ _ _ hy)

private lemma fd_self (hx : x ≠ 0) : fderiv ℝ (m.move t t) x = .id ℝ _ :=
  ContinuousLinearMap.ext (m.fderiv_move_self t hx)

lemma jac_self (hx : x ≠ 0) : halfJac (m.move t t) x = 1 := by
  simp [halfJac, m.fd_self t hx, ContinuousLinearMap.det]

lemma jac_inv (hx : x ≠ 0) :
    halfJac (m.move t s) (m.move s t x) * halfJac (m.move s t) x = 1 := by
  rw [m.jac_trans s t s hx, m.jac_self _ hx]

lemma move_jac_pos (hx : x ≠ 0) : 0 < halfJac (m.move s t) x :=
  pos_of_mul_pos_right (lt_of_lt_of_eq one_pos (m.jac_inv s t hx).symm) (Real.sqrt_nonneg _)

private lemma twist_jac {g : X 3 → ℝ} (hg : DifferentiableAt ℝ g x)
    (hr : ∀ t : ℝ, g (Real.exp t • x) = g x) :
    halfJac (fun x => Real.exp (g x) • x) x = Real.exp (3/2 * g x) := by
  have hx : fderiv ℝ g x x = 0 := by
    have h : DifferentiableAt ℝ g (Real.exp 0 • x) := by simpa using hg
    simpa [Function.comp_def, hr] using (h.hasFDerivAt.comp_hasDerivAt 0
      ((Real.hasDerivAt_exp 0).smul_const x)).deriv.symm
  have he : (fderiv ℝ (fun x => Real.exp (g x) • x) x).toLinearMap =
      Real.exp (g x) • LinearMap.transvection (fderiv ℝ g x).toLinearMap x := by
    erw [(hg.hasFDerivAt.exp.smul (hasFDerivAt_id x)).fderiv]
    refine LinearMap.ext fun y => ?_
    simp [LinearMap.transvection, smul_add, smul_smul]
  rw [halfJac, ContinuousLinearMap.det, he, LinearMap.det_smul, LinearMap.transvection.det]
  simp only [ContinuousLinearMap.coe_coe, hx, add_zero, mul_one,
    show Module.finrank ℝ (X 3) = 3 by simp [X], abs_pow, Real.abs_exp]
  rw [← Real.exp_nat_mul, show (↑(3:ℕ):ℝ) * g x = 3/2 * g x + 3/2 * g x by ring, Real.exp_add,
    ← sq, Real.sqrt_sq (Real.exp_pos _).le]

/-- Jacobian along the radial scan. Conjugating a dilation by `move` is a
variable dilation, but by `twist_jac` its Jacobian doesn't see angular derivatives. -/
lemma move_jac_smul (d : ℝ) (hx : x ≠ 0) :
    halfJac (m.move s t) (Real.exp d • x) =
      Real.exp (3/2 * (m.scale s t x - 1) * d) * halfJac (m.move s t) x := by
  let g y := m.scale s t (m.move t s y) * d
  have hy := m.move_ne s t hx
  have hg : DifferentiableAt ℝ g (m.move s t x) :=
    (show CAt 1 g _ by
      unfold g; est
      exact m.move_ne _ _ hy).differentiableAt (by simp)
  have eq : m.move s t ∘ (fun y => Real.exp d • y) =ᶠ[𝓝 x]
      (fun y => Real.exp (g y) • y) ∘ m.move s t := by
    filter_upwards [eventually_ne_nhds hx] with z hz
    simp [m.move_smul s t d hz, g, m.move_inv s t hz]
  have e := halfJac_congr eq
  rw [halfJac_comp (f := fun y => Real.exp d • y)
        (by fun_prop)
        (m.move_diff _ _ (smul_ne_zero (Real.exp_ne_zero _) hx)),
    twist_jac (differentiableAt_const d) (fun _ => rfl),
    halfJac_comp (g := fun y => Real.exp (g y) • y)
         (m.move_diff _ _ hx) (hg.exp.smul differentiableAt_id),
    twist_jac hg] at e
  · apply mul_right_cancel₀ (Real.exp_ne_zero (3/2 * d))
    rw [e, mul_right_comm _ (halfJac ..) (Real.exp _), ← Real.exp_add]
    simp only [g, m.move_inv s t hx]
    congr 2
    ring
  · intro r
    simp [g, m.move_smul t s r hy, m.scale_smul _ _ _ (Real.exp_pos _)]

private lemma jac_dens (f : X 3 → X 3) (x) : halfJac f x = (jac f x).dens := by
  unfold halfJac Mat.dens ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix']
  rfl

private lemma jac_ne (hx : x ≠ 0) : (jac (m.move s t) x).det ≠ 0 := by
  intro h
  have e := m.move_jac_pos s t hx
  simp [jac_dens, Mat.dens, h] at e

private lemma jac_C (hx : x ≠ 0) :
    CAt 40 (fun p : ℝ × X 3 => halfJac (m.move p.1 s) p.2) (t, x) := by
  simp_rw [jac_dens]
  refine CAt.dens ?_ (m.jac_ne _ _ hx)
  unfold jac
  est

lemma jac_der (hx : x ≠ 0) :
    HasDerivAt (fun u => halfJac (m.move t u) x) (divField (m.vel t) x / 2) t := by
  simp_rw [jac_dens]
  have h : HasDerivAt (fun u => jac (m.move t u) x) (jac (m.vel t) x) t := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    exact hasDerivAt_pi.mp (mixed (m.move t) t x (Pi.single j 1)) i
  have hd : DifferentiableAt ℝ Mat.dens (jac (m.move t t) x) :=
    (CAt.dens (show CAt 1 id _ by est) (m.jac_ne t t hx)).differentiableAt (by simp)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt t h
  rw [Mat.fderiv_dens (m.jac_ne t t hx)] at h2
  have e : jac (m.move t t) x = Mat.one 3 := by
    rw [← jac_id x]; unfold jac; rw [m.fd_self t hx, fderiv_id]
  rw [e] at h2
  simpa [Mat.dens] using! h2

/-! ## Transport laws -/

/-- Forward formulation of `push` (defined via backward characteristics). -/
lemma push_move (ψ) (hx : x ≠ 0) :
    halfJac (m.move s t) x • m.push s t ψ (m.move s t x) =
      (m.U s t x).mulVec (ψ x) := by
  simp only [push, ite_eq_right (m.move_ne s t hx), m.move_inv s t hx]
  rw [smul_smul, mul_comm, m.jac_inv s t hx, one_smul]

lemma push_self (h : Test ψ) : m.push t t ψ = ψ := by
  funext x
  by_cases hx : x = 0
  · simp [push, hx, (notMem_tsupport_iff_eventuallyEq.mp h.off).eq_of_nhds]
  · simp [push, hx, m.move_self _ hx, m.jac_self _ hx, m.U_self _ hx]

lemma push_trans (ψ) : m.push t v (m.push s t ψ) = m.push s v ψ := by
  funext x
  by_cases hx : x = 0
  · simp [push, hx]
  simp only [push, ite_eq_right hx, ite_eq_right (m.move_ne v t hx), m.move_trans v t s hx]
  rw [Matrix.mulVec_smul, smul_smul, mul_comm, m.jac_trans v t s hx, Matrix.mulVec_mulVec]
  have he : m.turn s t (m.move v s x) = ang (m.move v t x) := by
    rw [← m.move_ang s t (m.move_ne v s hx), m.move_trans v s t hx]
  rw [← m.U_ang t v, ← he, m.U_trans s t v (m.move_ne _ _ hx)]

lemma push_inv (h : Test ψ) : m.push t s (m.push s t ψ) = ψ := by
  rw [m.push_trans, m.push_self s h]

lemma push_shift (ψ) : m.push (s + m.L) (t + m.L) ψ = m.push s t ψ := by
  funext x
  by_cases hx : x = 0
  · simp [push, hx]
  simp only [push, ite_eq_right hx, m.move_add t s hx, m.U_add _ _ (m.move_ne _ _ hx)]
  rw [halfJac_congr ((eventually_ne_nhds hx).mono fun _ hy => m.move_add t s hy)]

lemma push_add (ψ φ) : m.push s t (ψ+φ) = m.push s t ψ + m.push s t φ := by
  funext x
  by_cases hx : x = 0 <;> simp [push, hx, Matrix.mulVec_add]

lemma push_sub (ψ φ) : m.push s t (ψ-φ) = m.push s t ψ - m.push s t φ := by
  rw [eq_sub_iff_add_eq, ← push_add, sub_add_cancel]

lemma proj_add (ψ φ) : m.proj (ψ+φ) = m.proj ψ + m.proj φ :=
  funext fun _ => Matrix.mulVec_add ..

lemma proj_proj (h : Test ψ) : m.proj (m.proj ψ) = m.proj ψ := by
  funext x
  by_cases hx : x = 0
  · simp [proj, hx, (notMem_tsupport_iff_eventuallyEq.mp h.off).eq_of_nhds]
  · simp only [proj, Matrix.mulVec_mulVec, m.proj_sq hx]

/-! ## Pushed tests -/

private lemma push_sup (ψ) : Function.support (m.push s t ψ) ⊆
    m.move s t '' Function.support ψ := by
  intro x hx
  by_cases hx0 : x = 0
  · exact (hx (by simp [hx0, push])).elim
  refine ⟨m.move t s x, ?_, m.move_inv _ _ hx0⟩
  intro h
  exact hx (by simp [push, h])

private lemma push_scan (ψ) (hx : x ≠ 0) (d : ℝ) :
    scan (m.push s t ψ) x d = halfJac (m.move t s) x •
      (m.U s t (m.move t s x)).mulVec (scan ψ (m.move t s x) (m.scale t s x * d)) := by
  simp only [scan, push, ite_eq_right (smul_ne_zero (Real.exp_ne_zero _) hx),
    m.move_smul _ _ d hx, m.move_jac_smul _ _ d hx, m.U_smul _ _ _ (Real.exp_pos _),
    Matrix.mulVec_smul, smul_smul]
  rw [← mul_assoc, ← Real.exp_add, mul_comm]
  rw [show 3/2*d + 3/2*(m.scale t s x - 1)*d = 3/2*(m.scale t s x*d) by ring]

private lemma push_cont (h : Continuous ψ) (hx : x ≠ 0) :
    ContinuousAt (m.push s t ψ) x := by
  have hJ : ContinuousAt (halfJac (m.move t s)) x :=
    (m.jac_C s t hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hU : CAt 40 (fun y => m.U s t (m.move t s y)) x := by
    est; exact m.move_ne _ _ hx
  refine (hJ.smul ((actL.continuous.continuousAt.comp hU.continuousAt).clm_apply
    (h.continuousAt.comp (m.move_diff t s hx).continuousAt))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp only [push, ite_eq_right hy]; rfl

private lemma push_test (h : Test ψ) :
    Test (m.push s t ψ) ∧ D (m.push s t ψ) =
      fun x => m.scale t s x • m.push s t (D ψ) x := by
  have hK : IsCompact (m.move s t '' tsupport ψ) :=
    h.compact.image_of_continuousOn fun _ hy =>
      (m.move_diff s t (ne_of_mem_of_not_mem hy h.off)).continuousAt.continuousWithinAt
  refine test_local hK ?_ ((m.push_sup s t ψ).trans (image_mono subset_closure)) ?_
    (fun _ => m.push_cont s t h.cont) (fun x hx => ?_) (fun x hx => ?_)
  · rintro ⟨y, hy, he⟩
    exact m.move_ne s t (ne_of_mem_of_not_mem hy h.off) he
  · intro x hx
    apply image_mono (D_support ψ)
    exact m.push_sup s t _ fun he => hx (by simp only [he, smul_zero])
  · exact (show CAt 1 (m.scale t s) _ by est).continuousAt.smul (m.push_cont _ _ h.contD hx)
  · rw [show scan _ _ = _ from funext (m.push_scan s t ψ hx), push, ite_eq_right hx]
    have hc := h.has (m.move t s x)
    rw [← mul_zero (m.scale t s x)] at hc
    have h' := (actL (m.U s t (m.move t s x))).hasFDerivAt.comp_hasDerivAt 0
      (hc.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul _))
    rw [mul_one, map_smul] at h'
    dsimp
    rw [smul_comm (m.scale t s x)]
    exact h'.const_smul (halfJac (m.move t s) x)

lemma test_push (h : Test ψ) : Test (m.push s t ψ) := (m.push_test s t h).1

/-- Transport and radial derivative. In variable `b` (log of radius-to-horizon
ratio at fixed angle), `move` is linear homogeneous with slope `scale`. The
half-density scan trivialization is compatible: `move_jac_smul` gives `push_scan`. -/
lemma D_push (h : Test ψ) (x) :
    D (m.push s t ψ) x = m.scale t s x • m.push s t (D ψ) x :=
  congrFun (m.push_test s t h).2 x

lemma push_reg (h : FineTest ψ) (x) :
    CAt 40 (fun p : ℝ × X 3 => m.push s p.1 ψ p.2) (t, x) := by
  by_cases hx : x = 0
  · subst x
    let K := (fun p : ℝ × X 3 => m.move s p.1 p.2) ''
      (Metric.closedBall t 1 ×ˢ tsupport ψ)
    have hK : IsCompact K := by
      refine ((isCompact_closedBall ..).prod h.compact).image_of_continuousOn ?_
      intro p hp
      have : CAt 1 (fun p : ℝ × X 3 => m.move s p.1 p.2) p := by
        est
        exact ne_of_mem_of_not_mem hp.2 h.off
      exact this.continuousAt.continuousWithinAt
    have ho : 0 ∉ K := by
      rintro ⟨p, hp, e⟩
      exact m.move_ne s p.1 (ne_of_mem_of_not_mem hp.2 h.off) e
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [prod_mem_nhds (Metric.closedBall_mem_nhds t one_pos)
      (hK.isClosed.isOpen_compl.mem_nhds ho)] with p hp
    by_contra hx
    obtain ⟨y, hy, e⟩ := m.push_sup s p.1 ψ hx
    exact hp.2 ⟨(p.1, y), ⟨hp.1, subset_closure hy⟩, e⟩
  · have hU : CAt 40 (fun p : ℝ × X 3 => m.U s p.1 (m.move p.1 s p.2)) (t, x) := by
      est
      exact m.move_ne _ _ hx
      exact hx
    have hm : CAt 40 (fun p : ℝ × X 3 => m.move p.1 s p.2) (t, x) := by est; exact hx
    refine ((m.jac_C s t hx).smul ((actL.contDiff.contDiffAt.comp _ hU).clm_apply
      ((h.reg _ trivial).comp _ hm))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hx)] with p hp
    simp only [push, ite_eq_right hp]
    rfl

lemma push_fine (h : FineTest ψ) : FineTest (m.push s t ψ) where
  compact := (m.test_push _ _ h.test).compact
  off := (m.test_push _ _ h.test).off
  reg x _ := (m.push_reg s t h x).comp _ (contDiffAt_const.prodMk contDiffAt_id)

/-- Half-density transport equation for pushed tests. Differentiate `push_move`
along the flow: on the LHS (`hleft`) we get the time derivative plus material
terms (including half divergence from the Jacobian); RHS (`hright`) gives B. -/
lemma push_der (h : FineTest ψ) (x) :
    HasDerivAt (fun u => m.push s u ψ x) (-m.G t (m.push s t ψ) x) t := by
  let f u := m.push s u ψ
  change HasDerivAt (fun u => f u x) (-m.G t (f t) x) t
  by_cases hx : x = 0
  · subst x
    have he := notMem_tsupport_iff_eventuallyEq.mp (m.push_fine s t h).off
    change f t =ᶠ[𝓝 0] 0 at he
    rw [show m.G t (f t) 0 = 0 by simp [G, halfD, he.eq_of_nhds, he.fderiv_eq], neg_zero]
    simpa [f, push] using hasDerivAt_const t (0 : Ten ℝ)
  have hL : DifferentiableAt ℝ (Function.uncurry f) (t, x) :=
    (m.push_reg s t h x).differentiableAt (by decide)
  have hchar : HasDerivAt (fun u => f u (m.move t u x))
      (fderiv ℝ (Function.uncurry f) (t, x) (1, m.vel t x)) t :=
    hL.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk (m.vel_deriv t hx))
      (by simp [m.move_self _ hx])
  have hleft := (m.jac_der t hx).fun_smul hchar
  rw [m.jac_self _ hx, one_smul, m.move_self _ hx] at hleft
  have e : (fun u => halfJac (m.move t u) x • f u (m.move t u x)) =
      fun u => (m.U t u x).mulVec (f t x) := by
    funext u
    rw [← m.push_move t u (f t) hx]
    simp only [f, m.push_trans]
  rw [e] at hleft
  have hright : HasDerivAt (fun u => (m.U t u x).mulVec (f t x))
      ((m.B t x).mulVec (f t x)) t := by
    have hU := m.U_deriv t t hx
    rw [m.turn_self _ hx, m.B_ang, m.U_self _ hx, mul_one] at hU
    exact (actL.flip (f t x)).hasFDerivAt.comp_hasDerivAt_of_eq t hU rfl
  have ht : DifferentiableAt ℝ (fun u => f u x) t :=
    hL.comp (f := fun u => (u, x)) t (differentiableAt_id.prodMk (differentiableAt_const x))
  refine ht.hasFDerivAt.hasDerivAt.congr_deriv ?_
  rw [G, halfD, ← hleft.unique hright, fderiv_uncurry hL]
  abel

/-! ## Change of variables -/

open MeasureTheory

private lemma ae0 : ∀ᵐ (x : X 3) ∂volume, x ≠ 0 := by simp [ae_iff]

/-- Size identity under transport as a scalar half-density. -/
lemma move_size {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X 3 → E}
    (he : ∀ x, x ≠ 0 → g x = halfJac (m.move s t) x • f (m.move s t x)) :
    size g = size f := by
  let S : Set (X 3) := {(0 : X 3)}ᶜ
  have hi : InjOn (m.move s t) S :=
    LeftInvOn.injOn (f₁' := m.move t s) fun _ hx => m.move_inv s t hx
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isClosed_singleton.measurableSet.compl)
    (fun _ hx => (m.move_diff s t hx).hasFDerivAt.hasFDerivWithinAt) hi
    (fun x => ‖f x‖ ^ 2)
  have hS : ∀ᵐ x ∂volume, x ∈ S := ae0
  have hI : ∀ᵐ x ∂volume, x ∈ m.move s t '' S :=
    ae0.mono fun x hx => ⟨_, m.move_ne t s hx, m.move_inv t s hx⟩
  rw [Measure.restrict_eq_self_of_ae_mem hI, Measure.restrict_eq_self_of_ae_mem hS] at h
  unfold size
  rw [h]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae0] with x hx
  rw [he x hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, halfJac,
    Real.sq_sqrt (abs_nonneg _), smul_eq_mul]

private lemma size_est {f g : Probe} (hf : CC f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, x ≠ 0 →
      ‖halfJac (m.move s t) x • g (m.move s t x)‖ ≤ B * ‖f x‖) :
    size g ≤ B * size f := by
  rw [← m.move_size s t (g := fun x => halfJac (m.move s t) x • g (m.move s t x))
    (f := g) (fun _ _ => rfl)]
  exact hf.dom_ae hB (ae0.mono h)

section
variable {s t} {A B : ℝ} {φ : Probe} (Q : X 3 → EndR)

private def actC : NNReal := ⟨actL.opNorm, actL.opNorm_nonneg⟩

private lemma jac_push_est
    (hQ : ∀ x, x ≠ 0 → ‖m.U s t x * Q x‖ ≤ B)
    (he : ∀ x, φ x = (Q x).mulVec (ψ x)) (hx : x ≠ 0) :
    ‖halfJac (m.move s t) x • m.push s t φ (m.move s t x)‖ ≤ actC * B * ‖ψ x‖ := by
  rw [m.push_move _ _ _ hx, he, Matrix.mulVec_mulVec]
  exact (actL.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hQ x hx) actC.coe_nonneg) (norm_nonneg _))

private lemma size_push_est (h : Test ψ) (hB : 0 ≤ B)
    (hQ : ∀ x, x ≠ 0 → ‖m.U s t x * Q x‖ ≤ B)
    (he : ∀ x, φ x = (Q x).mulVec (ψ x)) :
    size (m.push s t φ) ≤ actC * B * size ψ :=
  m.size_est s t h.cc (mul_nonneg actC.coe_nonneg hB) fun _ => m.jac_push_est Q hQ he

private lemma bound_push_est (h : Test ψ) (h' : Test φ) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hQ : ∀ x, x ≠ 0 → ‖m.U s t x * Q x‖ ≤ B)
    (hs : ∀ x, x ≠ 0 → m.scale t s x ≤ A)
    (he : ∀ x, φ x = (Q x).mulVec (ψ x))
    (hd : ∀ x, D φ x = (Q x).mulVec (D ψ x)) :
    size (m.push s t φ) ≤ A * actC * B * size ψ ∧
    bound (m.push s t φ) ≤ A * actC * B * bound ψ := by
  have h1 : size (m.push s t φ) ≤ A * actC * B * size ψ := by
    have := size_nonneg ψ
    exact (m.size_push_est Q h hB hQ he).trans
      (by gcongr; exact le_mul_of_one_le_left actC.coe_nonneg hA)
  refine ⟨h1, ?_⟩
  rw [bound, bound, mul_add]
  refine add_le_add h1 (m.size_est s t h.ccD (by positivity) fun x hx => ?_)
  have hy := m.move_ne s t hx
  rw [m.D_push _ _ h', smul_comm, norm_smul,
    Real.norm_of_nonneg (m.scale_pos _ _ hy).le, mul_assoc A, mul_assoc A]
  exact mul_le_mul (hs _ hy) (m.jac_push_est Q hQ hd hx) (norm_nonneg _) (by positivity)

end

private lemma sphere_bound {E : Type} [NormedAddCommGroup E]
    (f : ℝ → X 3 → E)
    (h : ∀ p : ℝ × X 3, p.2 ≠ 0 → ContinuousAt (fun u : ℝ × X 3 => f u.1 u.2) p)
    (ha : ∀ t x, f t (ang x) = f t x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc 0 m.L, ∀ x, x ≠ 0 → ‖f t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := 0) (b := m.L)).prod (isCompact_shell 3))
    |>.exists_bound_of_continuousOn fun p hp => (h _ (shell_ne hp.2)).continuousWithinAt
  refine ⟨max C 1, le_max_right .., fun t ht x hx => ?_⟩
  rw [← ha]
  exact (hC (t, ang x) ⟨ht, ang_mem hx⟩).trans (le_max_left ..)

/-- Bounds for push on a single period; to be used backward from its end. -/
lemma push_local :
    ∃ C ≥ (0:ℝ), ∀ t ∈ Icc 0 m.L, ∀ ψ, Test ψ →
      size (m.push m.L t ψ) ≤ C * size ψ ∧
      bound (m.push m.L t ψ) ≤ C * bound ψ := by
  obtain ⟨A, hA, hscale⟩ := m.sphere_bound (fun t => m.scale t m.L)
    (fun _ hp => (show CAt 1 _ _ by est).continuousAt)
    (fun _ => m.scale_ang _ _)
  obtain ⟨B, hB, hU⟩ := m.sphere_bound (m.U m.L)
    (fun _ hp => (show CAt 1 _ _ by est).continuousAt)
    (m.U_ang _)
  refine ⟨A * actC * B, by positivity, fun t ht ψ h =>
    m.bound_push_est (fun _ => 1) h h hA (by positivity) ?_ ?_ (by simp) (by simp)⟩
  · simpa using hU t ht
  · exact fun x hx => (le_abs_self _).trans (hscale t ht x hx)

private lemma ratio_forward :
    ∃ C > (0:ℝ), ∀ s t, s ≤ t → ∀ x, x ≠ 0 → m.ratio s t x ≤ C := by
  obtain ⟨_, _, u, hu, B, hB⟩ := m.red.freq
  have hu' : u ≤ 0 := by
    change u < -m.κ + 0.02 * m.κ^2 at hu
    linarith only [hu, m.kpos, mul_le_mul_of_nonneg_left m.small.le m.kpos.le]
  refine ⟨Real.exp B, Real.exp_pos _, fun s t hst x hx => ?_⟩
  rw [← Real.log_le_iff_le_exp (m.ratio_pos s t hx), ← m.factor_lift s t hx]
  exact (hB _ _ _ hst (m.seg s t hx)).2.trans
    (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hu' (sub_nonneg.mpr hst)))

lemma past_nonpos (n : ℕ) : m.past n ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) m.pos.le)

private lemma scale_bd :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n x, x ≠ 0 → m.scale 0 (m.past n) x ≤ A := by
  obtain ⟨C, hC, hC'⟩ := m.ratio_forward
  have hc (p : ℝ × X 3) (hp : p.2 ≠ 0) :
      ContinuousAt (Function.uncurry m.radial) p := by
    unfold Function.uncurry
    exact (show CAt 1 _ _ by est).continuousAt
  obtain ⟨A, hA, hA'⟩ := m.sphere_bound _ hc m.radial_ang
  obtain ⟨B, hB, hB'⟩ := m.sphere_bound (fun t x => (m.radial t x)⁻¹)
    (fun p hp => (hc p hp).inv₀ (m.radial_pos _ hp).ne')
    (by simp [m.radial_ang])
  refine ⟨max (A * (C * B)) 1, le_max_right .., fun n x hx => le_max_of_le_left ?_⟩
  have hy := m.turn_ne 0 (m.past n) hx
  have e := m.ratio_trans 0 (m.past n) 0 hx
  rw [m.ratio_self _ hx] at e
  rw [scale, div_eq_mul_inv, mul_inv, inv_eq_of_mul_eq_one_right e,
    m.per_past m.radial_add n]
  have h0 : 0 ∈ Icc 0 m.L := ⟨le_rfl, m.pos.le⟩
  have := m.radial_pos 0 hy
  have := m.ratio_pos (m.past n) 0 hy
  gcongr
  · exact (le_abs_self _).trans (hA' _ h0 x hx)
  · exact hC' _ _ (m.past_nonpos n) _ hy
  · exact (le_abs_self _).trans (hB' _ h0 _ hy)

/-! ## Dichotomy on tests -/

def back (n : ℕ) : Probe → Probe := m.push 0 (m.past n)
def forth (n : ℕ) : Probe → Probe := m.push (m.past n) 0

private lemma level_high : (1/2:ℝ) < m.c.r :=
  lt_of_lt_of_le (by norm_num : (1/2:ℝ) < 10000) (by exact_mod_cast m.high)

private lemma geometric (r : ℝ) (hr : r < 0) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ n, q^n = Real.exp (r * (0 - m.past n)) := by
  refine ⟨_, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hr m.pos)⟩,
    fun n => ?_⟩
  rw [← Real.exp_nat_mul, past, zero_sub, neg_neg, mul_left_comm]

/-- Slow tests contract backward in size. (No such estimate claimed with D.) -/
lemma slow_bound :
    ∃ C ≥ (0:ℝ), ∃ q ∈ Ioo (0:ℝ) 1, ∀ n ψ, Test ψ →
      size (m.back n (m.proj ψ)) ≤ C * q^n * size ψ := by
  obtain ⟨D, hD, hD'⟩ := m.red.dichotomy m.waveLike m.split.choose_spec m.level_high le_rfl
  obtain ⟨q, hq, eq⟩ := m.geometric (-0.30 * m.κ) (by linarith only [m.kpos])
  refine ⟨actC * D, by positivity, q, hq, fun n ψ h => ?_⟩
  rw [mul_assoc _ D, eq]
  exact m.size_push_est m.P h (by positivity)
    (fun x hx => (hD' 0 _ _ (m.trapped_lift 0 hx)).2 (m.past_nonpos n)) (fun _ => rfl)

/-- Fast tests contract forward in size AND bound. Indeed, `D_push` only costs the
backward scale, bounded above (`scale_bd` via the forward frequency ratio). -/
lemma fast_bound :
    ∃ C ≥ (0:ℝ), ∃ q ∈ Ioo (0:ℝ) 1, ∀ n ψ, Test ψ →
      size (m.forth n (ψ - m.proj ψ)) ≤ C * q^n * size ψ ∧
      bound (m.forth n (ψ - m.proj ψ)) ≤ C * q^n * bound ψ := by
  obtain ⟨A, hA, hA'⟩ := m.scale_bd
  obtain ⟨B, hB, hB'⟩ := m.red.dichotomy m.waveLike m.split.choose_spec m.level_high le_rfl
  obtain ⟨q, hq, eq⟩ := m.geometric (-15) (by norm_num)
  refine ⟨A * actC * B, by positivity, q, hq, fun n ψ h => ?_⟩
  rw [mul_assoc _ B, eq]
  refine m.bound_push_est (fun x => 1 - m.P x) h (h.sub (m.test_proj h)) hA
    (by positivity) (fun x hx => ?_) (hA' n) (fun x => ?_) (fun x => ?_)
  · rw [← m.projAt_past n hx]
    exact (hB' _ _ _ (m.trapped_lift _ hx)).1 (m.past_nonpos n)
  · simp [proj, Matrix.sub_mulVec]
  · rw [h.D_sub (m.test_proj h), m.D_proj h]
    simp [proj, Matrix.sub_mulVec]

lemma back_test (n) (h : Test ψ) : Test (m.back n ψ) := m.test_push _ _ h
lemma forth_test (n) (h : Test ψ) : Test (m.forth n ψ) := m.test_push _ _ h

lemma back_zero (h : Test ψ) : m.back 0 ψ = ψ := by simp [back, past, m.push_self _ h]
lemma forth_zero (h : Test ψ) : m.forth 0 ψ = ψ := by simp [forth, past, m.push_self _ h]

lemma back_one (ψ) : m.back 1 ψ = m.push m.L 0 ψ := by
  rw [back, ← m.push_shift]
  simp [past]

lemma back_forth (n) (h : Test ψ) : m.back n (m.forth n ψ) = ψ :=
  m.push_inv _ _ h

lemma back_iterate (n k) (ψ) : m.back n (m.back k ψ) = m.back (n+k) ψ := by
  unfold back
  rw [← m.per_past₂ 0 (m.past n) (f := fun s t => m.push s t _) (fun _ _ => m.push_shift ..) k,
    zero_add, m.push_trans, show m.past n + m.past k = m.past (n+k) by simp [past, add_mul, add_comm]]

lemma forth_succ (n) (ψ) : m.back 1 (m.forth (n+1) ψ) = m.forth n ψ := by
  rw [back, forth, m.push_trans, ← m.push_shift, m.past_succ, sub_add_cancel]
  simp [past, forth]

lemma proj_back (n) (ψ) : m.proj (m.back n ψ) = m.back n (m.proj ψ) := by
  funext x
  by_cases hx : x = 0
  · simp [proj, back, push, hx]
  simp only [proj, back, push, ite_eq_right hx, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hy := m.move_ne (m.past n) 0 hx
  have e := m.U_proj 0 (m.past n) hy
  rw [← m.move_ang _ _ hy, m.move_inv (m.past n) 0 hx,
    m.projAt_past n (ang_ne hx), m.proj_ang, m.projAt_zero] at e
  rw [e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab
