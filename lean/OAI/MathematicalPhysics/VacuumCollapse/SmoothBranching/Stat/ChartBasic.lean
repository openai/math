module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Geometry and calendar of the long chart

Coordinate relations, cutoffs, support and window.
Propagation length, window, buffers, the age budgets, damping and reach.
We use this after choosing the final frequency `Later` than all sharp
(level-two) data including the gentle order used in propagation.

The guiding inequalities are:
* `D = log N * √m`, so any fixed positive exponential damping rate
  makes time edges negligible;
* growth at rate `O(1/m)` fits in the age budget and is subpower
  through this duration;
* any fixed fraction of the damping pays all age losses, leaving sharp
  estimates;
* `buffer` (`exp (D / m^(3/4))`) dominates every such growth factor,
  though still subpower.

The reach barrier is posed with an external margin; this buys stability
under halo displacements as well as forward invariance (outward either
way), the latter by `Works.barrier_cone`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section

noncomputable section
open scoped RealArith Ultra.Grow

section
namespace Chart
open SmoothBranching.Extensions

open Cyl Matrix _root_.Filter
open scoped _root_.ContDiff Topology

variable (c : Chart)

/-! ## Basic properties -/

theorem R_pos (j : ℤ) (t : ℝ) : 0 < c.R j t :=
  mul_pos (by positivity) (Real.cosh_pos _)

theorem abs_tau_lt (t : ℝ) : |c.tau t| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

theorem damp_pos (t : ℝ) : 0 < c.damp t :=
  inv_pos.mpr (Real.cosh_pos _)

theorem damp_le_one (t : ℝ) : c.damp t ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_cosh _)

theorem phys_time (j : ℤ) (y : V 4) :
    c.phys j y 0 = 2 ^ j * Real.sinh (c.D * y 0) :=
  tx_zero ..

theorem phys_sp (j : ℤ) (y : V 4) :
    sp (c.phys j y) = (c.B * c.R j (y 0)) • sp y :=
  sp_tx ..

theorem R_add (i j : ℤ) (t : ℝ) : c.R (i+j) t = 2^i * c.R j t := by
  rw [R, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc, R]

theorem phys_eq (j : ℤ) (y : V 4) :
    c.phys j y = c.R j (y 0) • c.base y := by
  rw [phys, base, ← tx_smul, smul_smul, mul_comm (c.R ..) c.B, R, tau,
    Real.tanh_eq_sinh_div_cosh, mul_assoc, mul_div_cancel₀ _ (Real.cosh_pos _).ne']

theorem phys_add (i j : ℤ) (y : V 4) :
    c.phys (i+j) y = dy i (c.phys j y) := by
  rw [phys_eq, R_add, phys_eq, dy, mul_smul]

theorem rad_phys (j : ℤ) (y : V 4) :
    rad (c.phys j y) = c.R j (y 0) * c.rho y := by
  rw [phys_eq, rad_smul, abs_of_pos (c.R_pos ..), rho]

@[simp] theorem phys_zero (j : ℤ) : c.phys j 0 = 0 := by
  simp [phys]

@[simp] theorem coords_zero (j : ℤ) : c.coords j 0 = 0 := by
  simp [coords]

theorem coords_time (j : ℤ) (x : V 4) :
    c.coords j x 0 = Real.arsinh (x 0 / 2 ^ j) / c.D :=
  tx_zero ..

theorem coords_sp (j : ℤ) (x : V 4) :
    sp (c.coords j x) = (c.B * c.R j (c.coords j x 0))⁻¹ • sp x := by
  rw [coords_time]
  exact sp_tx ..

namespace Works

variable {c} (h : c.Works)
include h

theorem bPos : 0 < c.B := lt_of_lt_of_le (by positivity) h.bLarge

theorem dPos : 0 < c.D := zero_lt_one.trans_le h.dLarge

theorem coords_phys (j : ℤ) (y : V 4) :
    c.coords j (c.phys j y) = y := by
  dsimp only [coords]
  rw [phys_time, mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^j ≠ 0),
    Real.arsinh_sinh, mul_div_cancel_left₀ _ h.dPos.ne',
    phys_sp, inv_smul_smul₀ (mul_pos h.bPos (c.R_pos ..)).ne', tx_sp]

theorem phys_coords (j : ℤ) (x : V 4) :
    c.phys j (c.coords j x) = x := by
  rw [phys, coords_sp, smul_inv_smul₀ (mul_pos h.bPos (c.R_pos ..)).ne',
    coords_time, mul_div_cancel₀ _ h.dPos.ne', Real.sinh_arsinh,
    mul_div_cancel₀ _ (by positivity : (2:ℝ)^j ≠ 0), tx_sp]

theorem coords_add (i j : ℤ) (x : V 4) :
    c.coords (i+j) (dy i x) = c.coords j x := by
  conv_lhs => rw [← h.phys_coords j x]
  rw [← phys_add, h.coords_phys]

end Works

section Smooth

variable {n : ℕ∞ω}

theorem contDiff_tau : ContDiff ℝ n c.tau := by
  unfold tau
  simp only [Real.tanh_eq_sinh_div_cosh]
  exact ((contDiff_const.mul contDiff_id).sinh).div
    ((contDiff_const.mul contDiff_id).cosh) fun _ => (Real.cosh_pos _).ne'

theorem contDiff_damp : ContDiff ℝ n c.damp :=
  ((contDiff_const.mul contDiff_id).cosh).inv fun _ => (Real.cosh_pos _).ne'

theorem contDiff_R (j : ℤ) : ContDiff ℝ n (c.R j) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_id).cosh)

theorem contDiff_base : ContDiff ℝ n c.base :=
  (c.contDiff_tau.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).tx (contDiff_const.fun_smul contDiff_sp)

theorem continuous_rho : Continuous c.rho :=
  continuous_rad.comp (c.contDiff_base (n := 0)).continuous

theorem contDiffAt_rho {y : V 4} (hy : 0 < c.rho y) :
    ContDiffAt ℝ n c.rho y :=
  (contDiffAt_rad (rad_pos_iff.mp hy)).comp _ c.contDiff_base.contDiffAt

theorem contDiff_phys (j : ℤ) : ContDiff ℝ n (c.phys j) := by
  simp only [show c.phys j = _ from funext (c.phys_eq j)]
  exact ((c.contDiff_R j).comp (contDiff_apply ℝ ℝ (0 : Fin 4))).smul c.contDiff_base

theorem Works.contDiff_coords {c : Chart} (h : c.Works) (j : ℤ) :
    ContDiff ℝ n (c.coords j) := by
  have ht : ContDiff ℝ n (fun x : V 4 => Real.arsinh (x 0 / 2 ^ j) / c.D) :=
    (Real.contDiff_arsinh.comp ((contDiff_apply ℝ ℝ (0 : Fin 4)).div_const _)).div_const _
  exact ht.tx (((contDiff_const.mul ((c.contDiff_R j).comp ht)).inv
    fun _ => (mul_pos h.bPos (c.R_pos ..)).ne').smul contDiff_sp)

end Smooth

/-! ## First derivatives -/

theorem hasDerivAt_R (j : ℤ) (t : ℝ) :
    HasDerivAt (c.R j) (c.R j t * c.tau t * c.D) t := by
  have hh := (((hasDerivAt_id' t).const_mul c.D).cosh).const_mul (2 ^ j)
  rw [R, tau, Real.tanh_eq_sinh_div_cosh, mul_assoc (2 ^ j),
    mul_div_cancel₀ _ (Real.cosh_pos _).ne', mul_assoc]
  rw [mul_one] at hh
  exact hh

theorem hasDerivAt_damp (t : ℝ) :
    HasDerivAt c.damp (-c.damp t * c.tau t * c.D) t := by
  have hh := (((hasDerivAt_id' t).const_mul c.D).cosh).inv (Real.cosh_pos _).ne'
  refine hh.congr_deriv ?_
  rw [tau, Real.tanh_eq_sinh_div_cosh, damp]
  ring

theorem fderiv_phys (j : ℤ) (y v : V 4) :
    fderiv ℝ (c.phys j) y v =
      c.R j (y 0) • tx (c.D * v 0)
        (c.B • (sp v + (c.tau (y 0) * (c.D * v 0)) • sp y)) := by
  let u : ℝ → V 4 := fun s => y + s • v
  have hu : HasDerivAt u v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hz : u 0 = y := by simp [u]
  have ht : HasDerivAt (fun s => u s 0) (v 0) 0 := (hasDerivAt_pi.mp hu) 0
  have hh := ((ht.const_mul c.D).sinh.const_mul (2 ^ j)).tx
    ((((c.hasDerivAt_R j _).comp 0 ht).const_mul c.B).smul hu.sp)
  have eq := (((c.contDiff_phys j (n := 1)).differentiable one_ne_zero
    (u 0)).hasFDerivAt.comp_hasDerivAt 0 hu).unique hh
  simp only [Function.comp_apply, hz] at eq
  rw [eq, ← tx_smul]
  congr 1
  · rw [R, mul_assoc (2 ^ j)]
  · module

theorem J_zero (y : V 4) :
    c.J y 0 = tx 1 (-c.tau (y 0) • sp y) :=
  by rfl

theorem J_succ (y : V 4) (i : Fin 3) :
    c.J y i.succ = tx 0 (Pi.single i c.B⁻¹) :=
  by rfl

theorem step_apply (z : V 4) (i : Fin 4) :
    c.step z i = c.rate i * z i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [step, tx_zero, rate, ite_eq_left rfl]
  · rw [step, tx_succ, rate, ite_eq_right i.succ_ne_zero, one_mul, sp_apply]

theorem step_add (x y : V 4) : c.step (x + y) = c.step x + c.step y :=
  funext fun _ => by simp only [step_apply, Pi.add_apply, mul_add]

theorem step_smul (a : ℝ) (x : V 4) : c.step (a • x) = a • c.step x :=
  funext fun _ => by simp only [step_apply, Pi.smul_apply, smul_eq_mul]; exact mul_left_comm ..

namespace Works

variable {c} (h : c.Works)
include h

theorem fderiv_phys_step (j : ℤ) (y z : V 4) :
    fderiv ℝ (c.phys j) y (c.step z) =
      c.R j (y 0) • tx (z 0)
        (c.B • (sp z + (c.tau (y 0) * z 0) • sp y)) := by
  rw [fderiv_phys, step, tx_zero, sp_tx, mul_inv_cancel_left₀ h.dPos.ne']

theorem fderiv_phys_J (j : ℤ) (y : V 4) (i : Fin 4) :
    fderiv ℝ (c.phys j) y (c.step (c.J y i)) =
      c.R j (y 0) • Pi.single i 1 := by
  rw [h.fderiv_phys_step]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [J_zero, tx_zero, sp_tx, mul_one, neg_smul, neg_add_cancel, smul_zero,
      tx_single_zero]
  · rw [J_succ, tx_zero, sp_tx, mul_zero, zero_smul, add_zero, ← Pi.single_smul,
      smul_eq_mul, mul_inv_cancel₀ h.bPos.ne', tx_single_succ]

theorem pd_coords (j : ℤ) (y : V 4) (i : Fin 4) :
    c.R j (y 0) • pd i (c.coords j) (c.phys j y) =
      c.step (c.J y i) := by
  have eq := fderiv_comp y ((h.contDiff_coords (n := 1) j).differentiable one_ne_zero _)
    ((c.contDiff_phys (n := 1) j).differentiable one_ne_zero y)
  rw [show (c.coords j) ∘ (c.phys j) = id from funext (h.coords_phys j),
    fderiv_id] at eq
  rw [pd, ← map_smul, ← h.fderiv_phys_J,
    ← ContinuousLinearMap.comp_apply, ← eq]
  rfl

end Works

variable {E : Type*}

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_step_sum (f : V 4 → E) (y z : V 4) :
    fderiv ℝ f y (c.step z) = ∑ i, z i • c.delta i f y := by
  rw [fderiv_apply_eq_sum_pd]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [step_apply, delta, smul_smul, mul_comm]

theorem Works.pd_coords_comp {c} (h : Works c) (j : ℤ) {f : V 4 → E} {y : V 4}
    (hf : DifferentiableAt ℝ f y) (i : Fin 4) :
    c.R j (y 0) • pd i (f ∘ c.coords j) (c.phys j y) =
      ∑ k, c.J y i k • c.delta k f y := by
  rw [pd_comp _ ((h.contDiff_coords (n := 1) j).differentiable one_ne_zero _),
    ← map_smul, h.pd_coords, h.coords_phys, fderiv_step_sum]
  rwa [h.coords_phys]

/-- The rescaled physical derivative in chart coordinates. -/
theorem Works.pd_phys {c} (h : Works c) {j : ℤ} {f : V 4 → E} {y : V 4}
    (hf : DifferentiableAt ℝ f (c.phys j y)) (i : Fin 4) :
    c.R j (y 0) • pd i f (c.phys j y) =
      ∑ k, c.J y i k • c.delta k (f ∘ c.phys j) y := by
  rw [← fderiv_step_sum, fderiv_comp _ hf
    ((c.contDiff_phys (n := 1) j).differentiable one_ne_zero y),
    ContinuousLinearMap.comp_apply, h.fderiv_phys_J, map_smul, pd]

end

theorem J_mulVec (y : V 4) (q : ℝ) (ξ : V 3) :
    c.J y *ᵥ tx q ξ = tx (q - c.tau (y 0) * (sp y ⬝ᵥ ξ)) (c.B⁻¹ • ξ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [tx_zero, mulVec, J_zero, dotProduct, Fin.sum_univ_succ]
    simp only [tx_zero, one_mul, tx_succ, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, dotProduct]
  · rw [tx_succ, mulVec, J_succ, dotProduct, Fin.sum_univ_succ]
    simp only [tx_zero, zero_mul, zero_add, tx_succ]
    exact single_dotProduct ..

theorem det_J (y : V 4) : (c.J y).det = c.B⁻¹ ^ 3 := by
  rw [det_of_isUpperTriangular, Fin.prod_univ_succ]
  · simp [J_zero, J_succ, tx_zero, tx_succ]
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · intro h
    exact False.elim ((Fin.not_lt_zero j) h)
  refine Fin.cases ?_ (fun j => ?_) j
  · intro _
    rw [J_succ, tx_zero]
  intro h
  rw [J_succ, tx_succ, Pi.single_eq_of_ne ((Fin.succ_lt_succ_iff.mp h).ne)]

/-! ## Zones -/

variable {a b : ℝ} {y : V 4}

theorem rho_nonneg (y : V 4) : 0 ≤ c.rho y := rad_nonneg _

theorem abs_tau_le_rho (y : V 4) : |c.tau (y 0)| ≤ c.rho y := by
  apply le_trans _ (norm_le_rad _)
  rw [base, norm_tx, Real.norm_eq_abs]
  exact le_max_left ..

@[simp] theorem rho_zero : c.rho 0 = 0 := by
  simp [rho, base, tau]

theorem closed_zone (a : ℝ) : IsClosed (c.zone a) :=
  (isClosed_le (continuous_apply _).abs continuous_const).inter
    ((isClosed_le continuous_const c.continuous_rho).inter
      (isClosed_le c.continuous_rho continuous_const))

namespace Works

variable {c} (h : c.Works)
include h

theorem zone_mono : Monotone c.zone := by
  intro a b hab y hy
  refine ⟨?_, le_trans ?_ hy.2.1, ?_⟩
  · rarith [hab, hy.1]
  · exact div_le_div_of_nonneg_right (sub_le_sub_left hab _) h.bPos.le
  · rarith [hy.2.2, hab * h.bPos]

theorem zone_mem (hab : a < b) (hy : y ∈ c.zone a) : c.zone b ∈ 𝓝 y := by
  have lt : (2-b)/c.B < c.rho y :=
    ((div_lt_div_iff_of_pos_right h.bPos).mpr (sub_lt_sub_left hab _)).trans_le hy.2.1
  have t : |y 0| < (1+b)/10 := by rarith [hy.1, hab]
  have r : c.rho y < (1+b)*c.B/16 := by rarith [hy.2.2, hab * h.bPos]
  have cr := c.continuous_rho.continuousAt (x := y)
  filter_upwards [(continuous_apply 0).abs.continuousAt.eventually_lt continuousAt_const t,
    continuousAt_const.eventually_lt cr lt,
    cr.eventually_lt continuousAt_const r] with _ ht hl hr
  exact ⟨ht.le, hl.le, hr.le⟩

theorem rho_pos (hy : y ∈ c.zone 1) : 0 < c.rho y :=
  (div_pos (by norm_num) h.bPos).trans_le hy.2.1

theorem zero_notMem : (0 : V 4) ∉ c.zone 1 := fun hz => (h.rho_pos hz).ne' c.rho_zero

theorem phys_ne (hy : y ∈ c.zone 1) (j : ℤ) : c.phys j y ≠ 0 := by
  rw [← rad_pos_iff, rad_phys]
  exact mul_pos (c.R_pos ..) (h.rho_pos hy)

theorem b_sp_le_rho (y : V 4) : c.B * ‖sp y‖ ≤ c.rho y := by
  apply le_trans _ (norm_le_rad _)
  rw [base, norm_tx, norm_smul, Real.norm_of_nonneg h.bPos.le]
  exact le_max_right ..

theorem norm_sp (hy : y ∈ c.zone 1) : ‖sp y‖ ≤ 1/8 := by
  apply le_of_mul_le_mul_left _ h.bPos
  rarith [h.b_sp_le_rho y, hy.2.2]

theorem norm_le (hy : y ∈ c.zone 1) : ‖y‖ ≤ 1/5 := by
  rw [← tx_sp y, norm_tx, Real.norm_eq_abs]
  exact max_le (by rarith [hy.1]) (by rarith [h.norm_sp hy])

theorem compact_zone (ha : a ≤ 1) : IsCompact (c.zone a) := by
  apply (isCompact_closedBall 0 (1/5)).of_isClosed_subset (c.closed_zone a)
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact h.norm_le (h.zone_mono ha hy)

theorem rho_sq (y : V 4) :
    c.rho y ^ 2 = c.tau (y 0) ^ 2 + (c.B * rad (sp y)) ^ 2 := by
  rw [rho, base, rad_sq, ← abs_of_pos h.bPos, ← rad_smul, abs_of_pos h.bPos, rad_sq]
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ, sq]

theorem b_rad_sp_le_rho (y : V 4) : c.B * rad (sp y) ≤ c.rho y := by
  apply le_of_sq_le_sq _ (c.rho_nonneg y)
  rw [h.rho_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem rho_le (y : V 4) : c.rho y ≤ |c.tau (y 0)| + c.B * rad (sp y) := by
  have hp := mul_nonneg h.bPos.le (rad_nonneg (sp y))
  apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) hp)
  rw [h.rho_sq, add_sq, sq_abs]
  rarith [abs_nonneg (c.tau (y 0)) * hp]

end Works

/-! ## Cutoffs -/

open Real.smoothTransition

theorem cut_nonneg (a b : ℝ) (y : V 4) : 0 ≤ c.cut a b y :=
  mul_nonneg (mul_nonneg (mul_nonneg (nonneg _) (nonneg _)) (nonneg _)) (nonneg _)

theorem cut_le_one (a b : ℝ) (y : V 4) : c.cut a b y ≤ 1 :=
  (mul_le_of_le_one_left (nonneg _) ((mul_le_of_le_one_left
    (nonneg _) ((mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _))).trans (le_one _))).trans (le_one _)

namespace Works

variable {c} (h : c.Works)
include h

theorem cut_one (hw : Width a b) (hy : y ∈ c.zone a) : c.cut a b y = 1 := by
  have hpos := sub_pos.mpr hw.lt
  have ht := abs_le.mp hy.1
  have hr := (div_le_iff₀ h.bPos).mp hy.2.1
  have hs : 16*c.rho y / c.B ≤ 1+a := (div_le_iff₀ h.bPos).mpr (by rarith [hy.2.2])
  have aux {x : ℝ} (hx : 1*(b-a) ≤ x) : Real.smoothTransition (x/(b-a)) = 1 :=
    one_of_one_le ((le_div_iff₀ hpos).mpr hx)
  rw [cut, aux, aux, aux, aux, one_mul, one_mul, one_mul]
  · rarith [hs]
  · rarith [hr]
  · rarith [ht.1]
  · rarith [ht.2]

theorem cut_mem (hw : Width a b) (hy : c.cut a b y ≠ 0) : y ∈ c.zone b := by
  have aux {x : ℝ} (hx : Real.smoothTransition (x/(b-a)) ≠ 0) : 0 ≤ x := by
    by_contra! h
    exact hx (zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr hw.lt.le)))
  simp only [cut, mul_ne_zero_iff] at hy
  refine ⟨abs_le.mpr ⟨by rarith [aux hy.1.1.2], by rarith [aux hy.1.1.1]⟩,
    (div_le_iff₀ h.bPos).mpr (by rarith [aux hy.1.2]), ?_⟩
  rarith [(div_le_iff₀ h.bPos).mp (sub_nonneg.mp (aux hy.2))]

theorem cut_zone (hw : Width a b) (hy : c.cut a b y ≠ 0) : y ∈ c.zone 1 :=
  h.zone_mono hw.le_one (h.cut_mem hw hy)

theorem cut_zero (hw : Width a b) (hy : y ∉ c.zone b) : c.cut a b y = 0 :=
  not_not.mp fun hz => hy (h.cut_mem hw hz)

theorem cut_zero_near (hw : Width a b) (hy : y ∉ c.zone b) :
    c.cut a b =ᶠ[𝓝 y] 0 := by
  filter_upwards [(c.closed_zone b).isOpen_compl.mem_nhds hy] using fun _ hx => h.cut_zero hw hx

theorem cut_tsupport (hw : Width a b) : tsupport (c.cut a b) ⊆ c.zone b :=
  closure_minimal (fun _ => h.cut_mem hw) (c.closed_zone b)

theorem contDiff_cut (hw : Width a b) : ContDiff ℝ ∞ (c.cut a b) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ c.zone b
  · have hr := c.contDiffAt_rho (n := ∞) (h.rho_pos (h.zone_mono hw.le_one hy))
    have aux {f : V 4 → ℝ} (hf : ContDiffAt ℝ ∞ f y) :
        ContDiffAt ℝ ∞ (fun z => Real.smoothTransition (f z / (b-a))) y :=
      Real.smoothTransition.contDiff.contDiffAt.comp y (hf.div_const _)
    exact (((aux (by fun_prop)).mul (aux (by fun_prop))).mul
      (aux (by fun_prop))).mul (aux (by fun_prop))
  · exact contDiffAt_const.congr_of_eventuallyEq (h.cut_zero_near hw hy)

theorem mask_cut (hw : Width a b) : Mask (c.cut a b) := by
  refine ⟨h.contDiff_cut hw, c.zone 1, h.compact_zone le_rfl, ?_, fun _ => h.cut_zone hw⟩
  intro y hy
  exact ⟨fun e => h.zero_notMem (e ▸ hy), by rarith [h.norm_le hy]⟩

theorem cell (hy : y ∈ c.zone 1) : ‖y‖ < 1/2 := by
  rarith [h.norm_le hy]

theorem wrap_eq (hy : y ∈ c.zone 1) : Cyl.wrap y = y :=
  Cyl.wrap_eq (h.cell hy)

end Works

/-! ## Window bounds -/

theorem ell_phys (hr : 0 < c.rho y) (j : ℤ) :
    ell (c.phys j y) =
      shift j + Real.log (Real.cosh (c.D * y 0)) + Real.log (c.rho y) := by
  rw [ell, rad_phys, Real.log_mul (c.R_pos ..).ne' hr.ne', R,
    Real.log_mul (by positivity) (Real.cosh_pos _).ne', ← exp_shift, Real.log_exp]

theorem cosh_le (t : ℝ) : Real.cosh t ≤ Real.exp |t| := by
  rw [Real.cosh_eq]
  rarith [Real.exp_le_exp.mpr (le_abs_self t), Real.exp_le_exp.mpr (neg_le_abs t)]

theorem exp_abs_le (t : ℝ) : Real.exp |t| ≤ 2 * Real.cosh t := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  rarith [Real.exp_pos (-|t|)]

namespace Works

variable {c} (h : c.Works)
include h

theorem abs_log_rho (hy : y ∈ c.zone 1) : |Real.log (c.rho y)| ≤ Real.log c.B := by
  refine abs_le.mpr ⟨?_, Real.log_le_log (h.rho_pos hy) (by rarith [h.bPos, hy.2.2])⟩
  rw [← Real.log_inv]
  apply Real.log_le_log (inv_pos.mpr h.bPos)
  simpa only [show (2:ℝ)-1 = 1 by norm_num, one_div] using hy.2.1

theorem ell_bound {x : V 4} {j : ℤ} (hx : c.coords j x ∈ c.zone 1) :
    |ell x - shift j| ≤ c.D/5 + Real.log c.B := by
  rw [← h.phys_coords j x, ell_phys c (h.rho_pos hx)]
  set y := c.coords j x
  have h0 := Real.log_nonneg (Real.one_le_cosh (c.D * y 0))
  have h1 := Real.log_le_log (Real.cosh_pos _) (cosh_le (c.D * y 0))
  rw [Real.log_exp, abs_mul, abs_of_pos h.dPos] at h1
  have h2 := abs_le.mp (h.abs_log_rho hx)
  exact abs_le.mpr ⟨by rarith [h0, h.dPos, h2.1],
    by rarith [h1, hx.1 * h.dPos, h2.2]⟩

theorem finite_coords (x : V 4) :
    {j : ℤ | c.coords j x ∈ c.zone 1}.Finite := by
  apply (finite_shift_band (ell x - (c.D/5 + Real.log c.B))
    (ell x + (c.D/5 + Real.log c.B))).subset
  intro j hj
  have hx := abs_le.mp (h.ell_bound hj)
  exact ⟨by rarith [hx.2], by rarith [hx.1]⟩

theorem mem_rowsAt {j : ℤ} {x : V 4} :
    j ∈ c.rowsAt x ↔ c.coords j x ∈ c.zone 1 := by
  classical
  dsimp only [rowsAt]
  rw [dite_eq_left (h.finite_coords x), Set.Finite.mem_toFinset]
  rfl

theorem rowsAt_zero : c.rowsAt 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ => by
    rw [h.mem_rowsAt, coords_zero]
    exact h.zero_notMem

end Works

theorem mem_window {i j : ℤ} : i ∈ c.window j ↔ |i-j| ≤ c.span := by
  rw [window, Finset.mem_Icc, abs_le]
  omega

theorem window_symm {i j : ℤ} : i ∈ c.window j ↔ j ∈ c.window i := by
  rw [mem_window, mem_window, abs_sub_comm]

theorem window_of_shift {i j : ℤ} (h : |shift i - shift j| ≤ c.D/2) :
    i ∈ c.window j := by
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  rw [shift, shift, ← sub_mul, abs_mul, abs_of_pos (Real.log_pos (by norm_num))] at h
  rw [mem_window]
  have h' : |(i:ℝ) - j| ≤ c.D := by rarith [h, hl * abs_nonneg ((i:ℝ) - j)]
  exact_mod_cast h'.trans (Int.le_ceil c.D)

theorem window_inj {i j k p : ℤ} (hp : 2*c.span < p)
    (hi : i ∈ c.window k) (hj : j ∈ c.window k)
    (he : i ≡ j [ZMOD p]) : i = j := by
  rw [window, Finset.mem_Icc] at hi hj
  rcases le_total i j with hij|hji
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr hij) (by omega)
      (Int.modEq_iff_dvd.mp he)
    omega
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr hji) (by omega)
      (Int.modEq_iff_dvd.mp he.symm)
    omega

namespace Works

variable {c} (h : c.Works)
include h

theorem span_pos : 0 < c.span :=
  Int.ceil_pos.mpr h.dPos

theorem card_window (k : ℤ) : ((c.window k).card : ℤ) = 2*c.span + 1 := by
  have := h.span_pos
  rw [window, Int.card_Icc]
  omega

theorem rows_subset (hb : Real.log c.B ≤ c.D/20)
    {x : V 4} {k : ℤ} (hx : |ell x - shift k| ≤ c.D/4) :
    c.rowsAt x ⊆ c.window k := by
  intro j hj
  apply window_of_shift
  apply (abs_sub_le _ (ell x) _).trans
  rw [abs_sub_comm (shift j)]
  rarith [hx, hb, h.ell_bound (h.mem_rowsAt.mp hj)]

theorem rows_subset_of_mem (hb : Real.log c.B ≤ c.D/20)
    {x : V 4} {k : ℤ} (hk : k ∈ c.rowsAt x) :
    c.rowsAt x ⊆ c.window k := by
  apply h.rows_subset hb
  rarith [hb, h.ell_bound (h.mem_rowsAt.mp hk)]

/-- Outside zero, the finite sum for `pushes` is locally a fixed finite sum.
In fact no label not present already can join. -/
theorem rows_near {x : V 4} (hx : x ≠ 0) :
    ∀ᶠ z in 𝓝 x, c.rowsAt z ⊆ c.rowsAt x := by
  let r := c.D/5 + Real.log c.B + 1
  have hfin := finite_shift_band (ell x - r) (ell x + r)
  have he : ∀ᶠ z in 𝓝 x, ∀ j ∈ {j | shift j ∈ Set.Icc (ell x - r) (ell x + r)},
      j ∈ c.rowsAt z → j ∈ c.rowsAt x := by
    rw [Filter.eventually_all_finite hfin]
    intro j _
    simp only [h.mem_rowsAt]
    by_cases hj : c.coords j x ∈ c.zone 1
    · exact Eventually.of_forall fun _ _ => hj
    · filter_upwards [(h.contDiff_coords (n := 0) j).continuous.continuousAt
        ((c.closed_zone 1).isOpen_compl.mem_nhds hj)] using fun _ hz hj => (hz hj).elim
  filter_upwards [he, (contDiffAt_ell (m := 0) hx).continuousAt
    (Metric.ball_mem_nhds _ zero_lt_one)] with z he hz
  intro j hj
  refine he j ?_ hj
  have hz' : dist (ell z) (ell x) < 1 := hz
  rw [Real.dist_eq, abs_lt] at hz'
  have eb := abs_le.mp (h.ell_bound (h.mem_rowsAt.mp hj))
  unfold r
  exact ⟨by rarith [hz'.1, eb.2], by rarith [hz'.2, eb.1]⟩

end Works

/-! ## Push, pull and echo -/

section

variable [AddCommMonoid E] [Module ℝ E]

theorem pull_apply (j : ℤ) (a b : ℝ) (f : V 4 → E) (y : V 4) :
    c.pull j a b f y = c.cut a b (wrap y) • f (c.phys j (wrap y)) := by
  rw [pull_def]; rfl

theorem pull_cell (j : ℤ) (a b : ℝ) (f : V 4 → E) (hy : ‖y‖ < 1/2) :
    c.pull j a b f y = c.cut a b y • f (c.phys j y) := by
  rw [pull_apply, wrap_eq hy]

theorem tPer_pull (j : ℤ) (a b : ℝ) (f : V 4 → E) :
    Micro.TPer (c.pull j a b f) := by
  rw [pull_def]
  exact tPer_wrapFun _

theorem pull_recenter (i j : ℤ) (a b : ℝ) (f : V 4 → E) :
    c.pull j a b (recenter i f) = c.pull (i+j) a b f := by
  funext y
  rw [pull_apply, recenter_apply, pull_apply, phys_add]

variable {F : Type*} [AddCommMonoid F] [Module ℝ F]

theorem pull_map (j : ℤ) (a b : ℝ) (f : V 4 → E) (L : E →ₗ[ℝ] F) :
    c.pull j a b (L ∘ f) = L ∘ c.pull j a b f := by
  funext y
  rw [Function.comp_apply, pull_apply, pull_apply, map_smul]
  rfl

theorem push_map (j : ℤ) (a b : ℝ) (f : V 4 → E) (L : E →ₗ[ℝ] F) :
    c.push j a b (L ∘ f) = L ∘ c.push j a b f := by
  funext x
  rw [Function.comp_apply, push_apply, push_apply, map_smul]
  rfl

theorem pushes_map (a b : ℝ) (f : ℤ → V 4 → E) (L : E →ₗ[ℝ] F) :
    c.pushes a b (fun j => L ∘ f j) = L ∘ c.pushes a b f := by
  funext x
  rw [Function.comp_apply, pushes_apply, pushes_apply, map_sum]
  simp only [push_map, Function.comp_apply]

namespace Works

variable {c} (h : c.Works)
include h

theorem pull_zone (hw : Width a b) (j : ℤ) (f : V 4 → E) (hy : y ∈ c.zone a) :
    c.pull j a b f y = f (c.phys j y) := by
  rw [pull_cell _ _ _ _ _ (h.cell (h.zone_mono (hw.lt.le.trans hw.le_one) hy)),
    h.cut_one hw hy, one_smul]

theorem push_phys (j : ℤ) (a b : ℝ) (f : V 4 → E) (y : V 4) :
    c.push j a b f (c.phys j y) = c.cut a b y • f y := by
  rw [push_apply, h.coords_phys]

theorem push_off (hw : Width a b) {j : ℤ} {x : V 4} (hx : j ∉ c.rowsAt x)
    (f : V 4 → E) : c.push j a b f x = 0 := by
  have hr : c.coords j x ∉ c.zone b := fun e =>
    hx (h.mem_rowsAt.mpr (h.zone_mono hw.le_one e))
  rw [push_apply, h.cut_zero hw hr, zero_smul]

theorem pushes_zero (a b : ℝ) (f : ℤ → V 4 → E) :
    c.pushes a b f 0 = 0 := by
  rw [pushes_apply, h.rowsAt_zero, Finset.sum_empty]

theorem pushes_eq (hw : Width a b) (f : ℤ → V 4 → E)
    {x : V 4} {s : Finset ℤ} (hx : c.rowsAt x ⊆ s) :
    c.pushes a b f x = ∑ j ∈ s, c.push j a b (f j) x := by
  rw [pushes_apply]
  exact Finset.sum_subset hx (fun _ _ hj => h.push_off hw hj _)

theorem pushes_near (hw : Width a b) (f : ℤ → V 4 → E)
    {x : V 4} (hx : x ≠ 0) :
    c.pushes a b f =ᶠ[𝓝 x] ∑ j ∈ c.rowsAt x, c.push j a b (f j) := by
  filter_upwards [h.rows_near hx] with z hz
  rw [Finset.sum_apply, h.pushes_eq hw f hz]

theorem push_dy (i j : ℤ) (a b : ℝ) (f : V 4 → E) (x : V 4) :
    c.push (i+j) a b f (dy i x) = c.push j a b f x := by
  rw [push_apply, h.coords_add, push_apply]

theorem add_mem_rowsAt (i j : ℤ) (x : V 4) :
    i+j ∈ c.rowsAt (dy i x) ↔ j ∈ c.rowsAt x := by
  rw [h.mem_rowsAt, h.coords_add, h.mem_rowsAt]

theorem recenter_pushes (i : ℤ) (a b : ℝ) (f : ℤ → V 4 → E) :
    recenter i (c.pushes a b f) = c.pushes a b (fun j => f (i+j)) := by
  funext x
  rw [recenter_apply, pushes_apply, pushes_apply]
  symm
  exact Finset.sum_equiv (Equiv.addLeft i)
    (fun j => (h.add_mem_rowsAt i j x).symm) (fun j _ => (h.push_dy i j a b _ x).symm)

end Works

end

/-! ## Summability of damping over chart labels -/

theorem damp_R (j : ℤ) (t : ℝ) :
    c.damp t * c.R j t = 2^j := by
  rw [damp, R, mul_left_comm, inv_mul_cancel₀ (Real.cosh_pos _).ne', mul_one]

namespace Works

variable {c} (h : c.Works)
include h

theorem damp_rad (j : ℤ) (x : V 4) :
    c.damp (c.coords j x 0) * rad x = (2:ℝ)^j * c.rho (c.coords j x) := by
  conv_lhs => rhs; rw [← h.phys_coords j x, rad_phys]
  rw [← mul_assoc, damp_R]

theorem damp_compare {x : V 4} {i j : ℤ}
    (hi : i ∈ c.rowsAt x) (hj : j ∈ c.rowsAt x) :
    c.damp (c.coords i x 0) ≤ c.B ^ 2 * (2:ℝ) ^ (i-j) := by
  have hx : 0 < rad x := rad_pos_iff.mpr fun e =>
    Finset.notMem_empty i (by rwa [e, h.rowsAt_zero] at hi)
  have hrad : (2:ℝ)^j ≤ c.B * rad x := by
    have hl := (div_le_iff₀ h.bPos).mp (h.mem_rowsAt.mp hj).2.1
    calc
      _ ≤ c.B * ((2:ℝ)^j * c.rho (c.coords j x)) := by
        rarith [hl * (show 0 ≤ (2:ℝ)^j by positivity)]
      _ ≤ c.B * rad x := by
        rw [← h.damp_rad]
        rarith [c.damp_le_one (c.coords j x 0) * (mul_pos h.bPos hx)]
  apply le_of_mul_le_mul_right _ hx
  rw [h.damp_rad]
  calc
    _ ≤ 2^i * c.B := mul_le_mul_of_nonneg_left
      (by rarith [(h.mem_rowsAt.mp hi).2.2, h.bPos]) (by positivity)
    _ = c.B * 2^(i-j) * 2^j := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), sub_add_cancel, mul_comm]
    _ ≤ _ := by rarith [hrad * (mul_pos h.bPos (show 0 < (2:ℝ)^(i-j) by positivity))]

theorem sum_damp (x : V 4) {p : ℝ} (hp : 0 < p) :
    ∑ j ∈ c.rowsAt x, c.damp (c.coords j x 0) ^ p ≤
      (c.B ^ 2)^p * (1 - (2:ℝ)⁻¹ ^ p)⁻¹ := by
  let r := (2:ℝ)⁻¹ ^ p
  have rp : 0 < r := by unfold r; positivity
  have rl : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  change _ ≤ _ * (1-r)⁻¹
  rcases (c.rowsAt x).eq_empty_or_nonempty with he | he
  · rw [he, Finset.sum_empty]
    have := sub_pos.mpr rl
    positivity
  let j := (c.rowsAt x).max' he
  have hj := (c.rowsAt x).max'_mem he
  let f (i : ℤ) := (j-i).toNat
  have hh (i : ℤ) (hi : i ∈ c.rowsAt x) : -(f i : ℤ) = i-j := by
    have hle : i ≤ j := Finset.le_max' _ _ hi
    unfold f; omega
  calc
    _ ≤ (c.B ^ 2)^p * ∑ i ∈ c.rowsAt x, r ^ f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      unfold r
      rw [Real.rpow_pow_comm (by positivity), inv_pow, ← zpow_natCast (2:ℝ), ← zpow_neg,
        hh i hi, ← Real.mul_rpow (sq_nonneg _) (by positivity)]
      exact Real.rpow_le_rpow (c.damp_pos _).le (h.damp_compare hi hj) hp.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hinj : Set.InjOn f (c.rowsAt x) := by
        intro i hi k hk e
        have hi := hh i hi
        have hk := hh k hk
        omega
      have hs := hasSum_geometric_of_lt_one rp.le rl
      have heq : ∑ n ∈ (c.rowsAt x).image f, r ^ n = _ := Finset.sum_image hinj
      rw [← heq, ← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg rp.le _)

end Works

/-! ## Reach barrier -/

theorem continuous_barrier : Continuous c.barrier :=
  let f : V 4 → ℝ := fun y => (c.B / 10000) * |c.tau (y 0)|
  have hf : Continuous f := continuous_const.mul
      (((c.contDiff_tau (n := 0)).continuous.comp (continuous_apply _)).abs)
  ((c.continuous_rho.add hf).sub continuous_const).min
    ((continuous_const.sub (continuous_const.mul (continuous_rad.comp continuous_sp))).add hf)

namespace Works

variable {c} (h : c.Works)
include h

theorem rho_lower (hy : 0 ≤ c.barrier y) : 4 / c.B ≤ c.rho y := by
  have hl := (le_min_iff.mp hy).1
  rw [div_le_iff₀ h.bPos]
  rarith [hl, c.abs_tau_le_rho y * h.bPos, h.bLarge * c.rho_nonneg y]

theorem rho_upper (hy : 0 ≤ c.barrier y) : c.rho y ≤ c.B/32 := by
  have hu := (le_min_iff.mp hy).2
  rarith [hu, c.abs_tau_lt (y 0) * h.bPos, c.abs_tau_lt (y 0),
    h.rho_le y, h.bLarge]

theorem sp_barrier (hy : 0 ≤ c.barrier y) : ‖sp y‖ ≤ 1/32 := by
  apply le_of_mul_le_mul_left _ h.bPos
  rarith [h.b_sp_le_rho y, h.rho_upper hy]

theorem zone_barrier (ha : 0 ≤ a) (ht : |y 0| ≤ (1+a)/10) (hy : 0 ≤ c.barrier y) :
    y ∈ c.zone a := by
  refine ⟨ht, le_trans ?_ (h.rho_lower hy), ?_⟩
  · exact div_le_div_of_nonneg_right (by rarith [ha]) h.bPos.le
  · rarith [h.rho_upper hy, ha * h.bPos, h.bPos]

theorem zone_interval (ht : y 0 ∈ interval) (hy : 0 ≤ c.barrier y) :
    y ∈ c.zone (1/4) :=
  h.zone_barrier (by norm_num) (abs_le.mpr ⟨by rarith [ht.1], by rarith [ht.2]⟩) hy

theorem zone_near (ha : 0 ≤ a) (ht : |y 0| < (1+a)/10) (hy : 0 < c.barrier y) :
    c.zone a ∈ 𝓝 y := by
  filter_upwards [(continuous_apply 0).abs.continuousAt.eventually_lt continuousAt_const ht,
    continuousAt_const.eventually_lt c.continuous_barrier.continuousAt hy]
    with _ ht hy using h.zone_barrier ha ht.le hy.le

theorem barrier_launch (t : ℝ) {x : V 3} (hl : 1/128 ≤ c.B * rad x)
    (hu : c.B * rad x ≤ 1/2) : 1/256 ≤ c.barrier (tx t x) := by
  have hs := h.b_rad_sp_le_rho (tx t x)
  rw [sp_tx] at hs
  have hn := mul_nonneg (div_nonneg h.bPos.le (show (0:ℝ) ≤ 10000 by norm_num))
    (abs_nonneg (c.tau t))
  simp only [barrier, tx_zero, sp_tx]
  exact le_min (by rarith [hl, hs, hn]) (by rarith [hu, hn])

theorem coords_dy (j : ℤ) (x : V 4) : c.coords j (dy j x) = c.coords 0 x := by
  simpa only [add_zero] using h.coords_add j 0 x

/-- Injection of sources in the spot annulus. -/
theorem launch_spot (j : ℤ) {x : V 4} (hl : 1/128 ≤ rad x) (hu : rad x ≤ 1/2) :
    let y := c.coords j (dy j x)
    1/512 ≤ c.barrier y ∧ |c.D * y 0| ≤ 2 ∧ 1/2 ≤ c.damp (y 0) := by
  rw [h.coords_dy]
  dsimp only
  set y := c.coords 0 x
  have he : c.D * y 0 = Real.arsinh (x 0) := by
    unfold y
    rw [coords_time, zpow_zero, div_one, mul_div_cancel₀ _ h.dPos.ne']
  have hx : |x 0| ≤ 1/2 :=
    (norm_le_pi_norm x 0).trans ((norm_le_rad x).trans hu)
  have hc : Real.cosh (c.D * y 0) ≤ 4/3 := by
    rw [he, Real.cosh_arsinh]
    apply Real.sqrt_le_iff.mpr
    have hh := abs_le.mp hx
    exact ⟨by norm_num, by rarith [hh.1 * hh.2]⟩
  have hd : 3/4 ≤ c.damp (y 0) := by
    rw [damp, ← one_div, le_div_iff₀ (Real.cosh_pos _)]
    rarith [hc]
  have hr : c.damp (y 0) * rad x = c.rho y := by
    simpa only [zpow_zero, one_mul] using h.damp_rad 0 x
  have hu' : c.rho y ≤ 1/2 := hr ▸
    (mul_le_of_le_one_left (rad_nonneg x) (c.damp_le_one _)).trans hu
  have hl' : 3/4 * (1/128) ≤ c.rho y := by
    rw [← hr]
    exact mul_le_mul hd hl (by norm_num) (c.damp_pos _).le
  have hn := mul_nonneg (div_nonneg h.bPos.le (show (0:ℝ) ≤ 10000 by norm_num))
    (abs_nonneg (c.tau (y 0)))
  refine ⟨le_min (by rarith [hl', hn]) (by rarith [hu', hn, h.b_rad_sp_le_rho y]),
    ?_, by rarith [hd]⟩
  rarith [hc, exp_abs_le (c.D * y 0), Real.add_one_le_exp |c.D * y 0|]

private theorem barrier_iff (δ : ℝ) (j : ℤ) (y : V 4) :
    let x := c.phys j y
    let r := c.R j (y 0)
    δ ≤ c.barrier y ↔
      (δ + 1/256) * r ≤ rad x + c.B/10000 * |x 0| ∧
      rad (sp x) ≤ (1 - δ) * r + c.B/10000 * |x 0| := by
  dsimp only
  have hr := c.R_pos j (y 0)
  have he : |c.phys j y 0| = c.R j (y 0) * |c.tau (y 0)| := by
    rw [phys_eq, Pi.smul_apply, base, tx_zero, smul_eq_mul, abs_mul, abs_of_pos hr]
  rw [he, rad_phys, phys_sp, rad_smul, abs_of_pos (mul_pos h.bPos hr)]
  rw [barrier, le_min_iff]
  conv_lhs =>
    lhs
    rw [← mul_le_mul_iff_of_pos_right hr]
  conv_lhs =>
    rhs
    rw [← mul_le_mul_iff_of_pos_right hr]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by rarith [h₁], by rarith [h₂]⟩

end Works

theorem R_sq (j : ℤ) (y : V 4) :
    c.R j (y 0) ^ 2 = ((2:ℝ)^j)^2 + (c.phys j y 0)^2 := by
  rw [R, phys_time]
  rarith [Real.cosh_sq_sub_sinh_sq (c.D * y 0) * (((2:ℝ)^j)^2)]

theorem time_le_R (j : ℤ) (y : V 4) : |c.phys j y 0| ≤ c.R j (y 0) := by
  rw [phys_eq, Pi.smul_apply, base, tx_zero, smul_eq_mul, abs_mul,
    abs_of_pos (c.R_pos ..)]
  exact mul_le_of_le_one_right (c.R_pos ..).le (c.abs_tau_lt _).le

theorem R_sub_mem {z : V 4} {j : ℤ} (ht : |c.phys j y 0| ≤ |c.phys j z 0|) :
    c.R j (z 0) - c.R j (y 0) ∈
      Set.Icc 0 (|c.phys j z 0| - |c.phys j y 0|) := by
  refine ⟨sub_nonneg.mpr (le_of_sq_le_sq ?_ (c.R_pos ..).le), sub_le_iff_le_add.mpr ?_⟩
  · rw [c.R_sq j y, c.R_sq j z]
    exact add_le_add le_rfl (sq_le_sq.mpr ht)
  apply le_of_sq_le_sq _ (add_nonneg (sub_nonneg.mpr ht) (c.R_pos ..).le)
  rarith [c.R_sq j y, c.R_sq j z, sq_abs (c.phys j y 0), sq_abs (c.phys j z 0),
    ht * c.time_le_R j y]

theorem rad_sp_le (x : V 4) : rad (sp x) ≤ rad x := by
  apply le_of_sq_le_sq _ (rad_nonneg x)
  rw [rad_sq, rad_sq]
  conv_rhs => rw [dotProduct, Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

/-- A cone of generous but bounded speed, proceeding outward,
preserves the margin in the reach barriers. -/
theorem Works.barrier_cone {c} (h : Works c) {z : V 4} {j : ℤ}
    (ht : |c.phys j y 0| ≤ |c.phys j z 0|)
    (hs : rad (c.phys j z - c.phys j y) ≤
      c.B/20000 * (|c.phys j z 0| - |c.phys j y 0|))
    {δ : ℝ} (hu : δ ≤ 1) (hy : δ ≤ c.barrier y) :
    δ ≤ c.barrier z := by
  obtain ⟨hl, hr⟩ := c.R_sub_mem ht
  obtain ⟨hy1, hy2⟩ := (h.barrier_iff δ j y).mp hy
  apply (h.barrier_iff δ j z).mpr
  set x := c.phys j y
  set w := c.phys j z
  constructor
  · have h1 := rad_sub_rad_le x w
    rw [rad_sub_comm] at h1
    rarith [hy1, hs, ht, h1, hu * hl, hr, h.bLarge * ht]
  · have h2 := rad_sub_rad_le (sp w) (sp x)
    rw [← sp_sub] at h2
    rarith [hy2, h2, rad_sp_le (w-x), hs, hu * hl, h.bPos * ht]

theorem hasDerivAt_tau (t : ℝ) : HasDerivAt c.tau (c.damp t ^ 2 * c.D) t := by
  have hd := (hasDerivAt_id' t).const_mul c.D
  unfold tau
  simp only [Real.tanh_eq_sinh_div_cosh]
  refine (hd.sinh.div hd.cosh (Real.cosh_pos _).ne').congr_deriv ?_
  rw [damp, inv_pow, div_eq_inv_mul]
  congr 1
  rarith [Real.cosh_sq_sub_sinh_sq (c.D * t) * c.D]

namespace Works

variable {c} (h : c.Works)
include h

theorem abs_tau_sub (t s : ℝ) : |c.tau t - c.tau s| ≤ c.D * |t-s| := by
  apply convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (c.hasDerivAt_tau t).differentiableAt) _ (Set.mem_univ _) (Set.mem_univ _)
  intro u _
  rw [(c.hasDerivAt_tau u).deriv, Real.norm_of_nonneg
    (mul_nonneg (sq_nonneg _) h.dPos.le)]
  exact mul_le_of_le_one_left h.dPos.le
    (pow_le_one₀ (c.damp_pos _).le (c.damp_le_one _))

variable {z : V 4} {d : ℝ}

theorem norm_base_sub (ht : c.D * |y 0 - z 0| ≤ d) (hx : ‖sp y - sp z‖ ≤ d) :
    ‖c.base y - c.base z‖ ≤ c.B * d := by
  rw [base, base, ← tx_sub, norm_tx, Real.norm_eq_abs,
    ← smul_sub, norm_smul, Real.norm_of_nonneg h.bPos.le]
  refine max_le ?_ (mul_le_mul_of_nonneg_left hx h.bPos.le)
  exact ((h.abs_tau_sub _ _).trans ht).trans
    (le_mul_of_one_le_left ((norm_nonneg _).trans hx) (by rarith [h.bLarge]))

theorem abs_rho_sub (ht : c.D * |y 0 - z 0| ≤ d) (hx : ‖sp y - sp z‖ ≤ d) :
    |c.rho y - c.rho z| ≤ 2 * (c.B * d) := by
  apply (abs_rad_sub_rad_le ..).trans
  apply (rad_le _).trans
  refine mul_le_mul ?_ (h.norm_base_sub ht hx) (norm_nonneg _) (by norm_num)
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

theorem barrier_sub (ht : c.D * |y 0 - z 0| ≤ d) (hx : ‖sp y - sp z‖ ≤ d) :
    c.barrier y - c.barrier z ≤ 3 * (c.B * d) := by
  have hτ : |c.tau (y 0)| - |c.tau (z 0)| ≤ d :=
    (abs_le.mp (abs_abs_sub_abs_le_abs_sub _ _)).2.trans ((h.abs_tau_sub _ _).trans ht)
  have hd := (norm_nonneg _).trans hx
  have hr : rad (sp z) - rad (sp y) ≤ 2*d := by
    apply (rad_sub_rad_le ..).trans
    rw [rad_sub_comm]
    apply (rad_le _).trans
    refine mul_le_mul ?_ hx (norm_nonneg _) (by norm_num)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h₁ : c.barrier y ≤ c.rho y + (c.B / 10000) * |c.tau (y 0)| - 1/256 :=
    min_le_left ..
  have h₂ : c.barrier y ≤ 1 - c.B * rad (sp y) + (c.B / 10000) * |c.tau (y 0)| :=
    min_le_right ..
  rw [sub_le_comm]
  apply le_min
  · rarith [h₁, hτ * h.bPos, (abs_le.mp (h.abs_rho_sub ht hx)).2, hd * h.bPos]
  · rarith [h₂, hτ * h.bPos, hr * h.bPos, hd * h.bPos]

end Works

end Chart
end

/-! # Calendar -/

section
namespace Chart

open Ultra Cyl

variable {c : Hy Chart} {s t : Hy ℝ}

/-! ## Age budget -/

private theorem age_cases (c : Hy Chart) (t : Hy ℝ) :
    let b := Budget.poly 0 (Real.exp (|c.D * t| / c.m))
    (b ≤ sharp ∧ age c t = sharp) ∨ (sharp ≤ b ∧ age c t = b) := by
  dsimp only [age]
  split
  · exact .inl ⟨by assumption, rfl⟩
  · rename_i h
    exact .inr ⟨(total_of (α := Budget) (· ≤ ·) _ _).resolve_right h, rfl⟩

theorem sharp_le_age (c : Hy Chart) (t : Hy ℝ) : sharp ≤ age c t := by
  rcases age_cases c t with h | h <;> rw [h.2]
  · exact h.1

theorem sharp_le_mid (c : Hy Chart) : sharp ≤ mid c := sharp_le_age c 1

theorem age_exp (c : Hy Chart) (t : Hy ℝ) :
    Real.exp (|c.D * t| / c.m) ≲[age c t] 1 := by
  let x : Hy ℝ := Real.exp (|c.D * t| / c.m)
  have hb : Budget.poly 0 x ≤ age c t := by
    rcases age_cases c t with h | h <;> rw [h.2]
    · exact h.1
  apply (age c t).bound_one.mpr
  apply hb
  refine ⟨1, .const _, .of_forall ?_⟩
  intro
  dsimp only
  rw [abs_of_pos (Real.exp_pos _), Real.rpow_one]
  exact le_max_right ..

private theorem powers_zero (b : Budget) : b.StdPowers 0 := by
  intro d hd x hx
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  have hb := hx.pow n
  simp only [one_pow] at hb
  apply Budget.Bound.trans _ hb
  exact Budget.Bound.of_ev_eq (hn.mono fun h => by rw [h])

theorem age_le {b : Budget} (hb : sharp ≤ b)
    (he : Real.exp (|c.D * t| / c.m) ≲[b] 1) : age c t ≤ b := by
  rcases age_cases c t with h | h <;> rw [h.2]
  · exact hb
  exact Budget.poly_le (powers_zero b)
    (b.max_ok (b.const _) (b.bound_one.mp he))

private theorem exp_subpow {x H : Hy ℝ} (hH : Huge 0 H) (hx : x ≺ Real.log H) :
    Real.exp x ≲[Budget.subpow 0 H] 1 := by
  apply hH.bound_subpow_iff.mpr
  intro ε hε he
  obtain ⟨a, ha⟩ := std_zero_iff.mp hε
  have ha' : 0 < a := ev_const.mp (by
    filter_upwards [ha, he] with i hh hp
    rwa [hh] at hp)
  have hle : Ev (x ≤ Real.log H * a) := by ugrow [hx, ha', hH.log.pos]
  filter_upwards [ha, hle, hH.pos] with i hh hx hp
  rw [hh, abs_one, mul_one, abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos hp]
  exact Real.exp_le_exp.mpr hx

theorem age_le_subpow {H : Hy ℝ} (hH : Huge 2 H)
    (h : |c.D * t| / c.m ≺ Real.log H) :
    age c t ≤ Budget.subpow 0 H := by
  have h0 := hH.of_level (Nat.zero_le _)
  exact age_le ((h0.le_subpow_iff (powers_zero sharp)).mpr (sharp_huge hH))
    (exp_subpow h0 h)

/-! ## Valid calendars -/

variable [Freq]
local notation "N" => Freq.N

namespace Valid

variable (h : Valid c)
include h

theorem bPos : Ev (0 < c.B) := h.bLarge.mono fun hh => (by positivity : (0:ℝ) < 10^6).trans_le hh

theorem bSize : c.B ≐[sharp] 1 :=
  ⟨h.bBound, by ugrow [h.bLarge]⟩

theorem mSize : c.m ≐[sharp] 1 :=
  ⟨h.mBound, by ugrow [h.mHuge.one_lt]⟩

theorem mStrict : 1 ≺ c.m := by
  ugrow [h.mHuge.one_strict]

theorem log_b : Real.log c.B ≲[sharp] 1 := by
  have hlo : Ev (0 ≤ Real.log c.B) := h.bLarge.mono fun hh =>
    Real.log_nonneg (le_trans (by norm_num) hh)
  have hhi : Ev (Real.log c.B ≤ c.B) := h.bPos.mono fun hh => Real.log_le_self hh.le
  ugrow [hlo, hhi, h.bBound]

theorem logN_lt : Real.log N ≺ c.D := by
  ugrow [h.duration, Freq.huge.log.pos, h.mStrict, h.mHuge.pos]

theorem dPos : Ev (0 < c.D) := by
  ugrow [h.duration, Freq.huge.log.pos, h.mHuge.pos]

theorem dSize : c.D ≐[sharp] Real.log N := by
  ugrow [h.duration, h.mSize, h.mHuge.pos]

theorem works : Ev c.Works := by
  have hd : Ev (1 ≤ c.D) := by ugrow [h.logN_lt, h.dPos, Freq.huge.log.one_lt]
  filter_upwards [h.bLarge, hd] with _ hb hd using ⟨hb, hd⟩

/-- The age remembers even the natural elapsed time when it is unbounded. -/
theorem elapsed (t : Hy ℝ) : c.D * t ≲[age c t] 1 := by
  have he := age_exp c t
  have hle : Ev (|c.D*t| / c.m ≤ Real.exp (|c.D*t| / c.m)) :=
    .of_forall (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  ugrow [he, hle, h.mHuge.pos, h.mBound, sharp_le_age c t]

theorem dMid : c.D ≲[mid c] 1 := by
  simpa only [mid, mul_one] using h.elapsed 1

theorem age_compare {x : Hy ℝ} (hx : x ≲[sharp] 1) (k : ℕ)
    (hs : Ev (|c.D*s| ≤ (k:ℝ) * |c.D*t| + x)) :
    age c s ≤ age c t := by
  have hx' := sharp_exp (show x / c.m ≲[sharp] 1 by ugrow [hx, h.mSize])
  have hle : Ev (Real.exp (|c.D*s| / c.m) ≤
      Real.exp (|c.D*t| / c.m) ^ k * Real.exp (x / c.m)) := by
    filter_upwards [hs, h.mHuge.pos] with i hs hm
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← mul_div_assoc, ← add_div]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs hm.le)
  have hp := (age_exp c t).pow k
  simp only [one_pow] at hp
  apply age_le (sharp_le_age c t)
  have hn : Ev (0 < Real.exp (|c.D*s| / c.m)) := .of_forall (Real.exp_pos _)
  ugrow [hle, hn, hp, hx', sharp_le_age c t]

theorem age_mono (hst : s ≲ t) : age c s ≤ age c t := by
  have hd : c.D*s ≲ c.D*t := by ugrow [hst]
  obtain ⟨C, _, hC⟩ := hd
  obtain ⟨k, hk⟩ := exists_nat_gt C
  apply h.age_compare (x := 0) (by ugrow []) k
  filter_upwards [hC] with i hC
  rw [add_zero]
  exact hC.trans (mul_le_mul_of_nonneg_right hk.le (abs_nonneg _))

theorem age_le_mid (ht : t ≲ 1) : age c t ≤ mid c := h.age_mono ht

theorem age_eq_of_near (hst : c.D * (s-t) ≲[sharp] 1) : age c s = age c t := by
  have hx : |c.D*(s-t)| ≲[sharp] 1 := by ugrow [hst]
  apply le_antisymm
  · apply h.age_compare hx 1
    exact .of_forall (by
      intro
      rw [mul_sub, Nat.cast_one, one_mul, add_comm]
      exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub ..))
  · apply h.age_compare hx 1
    exact .of_forall (by
      intro
      rw [mul_sub, Nat.cast_one, one_mul, abs_sub_comm, add_comm]
      exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub ..))

theorem age_sharp_iff : age c t = sharp ↔ c.D * t ≲[sharp] 1 := by
  refine ⟨fun he => he ▸ h.elapsed t, fun ht =>
    le_antisymm (age_le le_rfl ?_) (sharp_le_age ..)⟩
  exact sharp_exp (by ugrow [ht, h.mSize])

end Valid

omit [Freq] in
theorem damp_order (c : Hy Chart) (t : Hy ℝ) :
    c.damp t ≐ (Real.exp |c.D*t|)⁻¹ := by
  have hl : Ev (Real.cosh (c.D*t) ≤ Real.exp |c.D*t|) := .of_forall (cosh_le _)
  have hu : Ev (Real.exp |c.D*t| ≤ 2 * Real.cosh (c.D*t)) := .of_forall (exp_abs_le _)
  have hp : Ev (0 < Real.cosh (c.D*t)) := .of_forall (Real.cosh_pos _)
  unfold damp
  ugrow [hl, hu, hp]

namespace Valid

variable (h : Valid c)
include h

theorem age_le_damp (ht : age c t ≠ sharp) :
    age c t ≤ Budget.subpow 0 (Real.exp |c.D*t|) := by
  have hs : 1 ≺[sharp] c.D*t := mt h.age_sharp_iff.mpr ht
  have hg : Huge 2 |c.D*t| :=
    (sharp_huge_iff (.of_forall (abs_nonneg _))).mp (by ugrow [hs])
  apply Chart.age_le_subpow hg.exp
  simp only [Real.log_exp]
  ugrow [hs, h.mStrict]

theorem damp_strict (ht : age c t ≠ sharp) : c.damp t ≺[age c t] 1 := by
  have hs : 1 ≺[sharp] c.D*t := mt h.age_sharp_iff.mpr ht
  have hg : Huge 2 |c.D*t| :=
    (sharp_huge_iff (.of_forall (abs_nonneg _))).mp (by ugrow [hs])
  ugrow [(hg.exp.of_level (Nat.zero_le _)).one_strict, damp_order c t, h.age_le_damp ht]

theorem damp_pow_strict (ht : age c t ≠ sharp) {p : ℝ} (hp : 0 < p) :
    c.damp t ^ p ≺[age c t] 1 := by
  intro he
  apply h.damp_strict ht
  apply (Budget.bound_rpow_iff (powers_zero _) (.const p) (.of_forall hp)
    (.of_forall zero_le_one) (.of_forall (damp_pos _ _).le)).mp
  simpa only [Real.one_rpow] using he

/-- Dating losses can be paid from any fixed positive power of damping. -/
theorem pay {x y : Hy ℝ} (hx : x ≲[age c t] y) {p : ℝ} (hp : 0 < p) :
    x * c.damp t ^ p ≲[sharp] y := by
  by_cases ht : age c t = sharp
  · rw [ht] at hx
    have hd : c.damp t ^ p ≲[sharp] 1 :=
      Budget.Bound.of_abs_le (.of_forall (by
        intro
        rw [abs_of_pos (Real.rpow_pos_of_pos (damp_pos _ _) _), abs_one]
        exact Real.rpow_le_one (damp_pos _ _).le (damp_le_one _ _) hp.le))
    ugrow [hx, hd]
  ugrow [hx, h.damp_pow_strict ht hp]

theorem pay_bound {x y : Hy ℝ} {p : ℝ} (hp : 0 < p)
    (hx : x ≲[age c t] y * c.damp t ^ p) :
    x ≲[sharp] y := by
  have hd : Ev (0 < c.damp t ^ p) :=
    .of_forall (Real.rpow_pos_of_pos (damp_pos ..) _)
  have hx' : x / c.damp t ^ p ≲[age c t] y := by ugrow [hx, hd]
  ugrow [h.pay hx' hp, hd]

theorem damp_sharp (ht : age c t = sharp) : c.damp t ≐[sharp] 1 := by
  have he := sharp_exp (show |c.D*t| ≲[sharp] 1 by ugrow [h.age_sharp_iff.mp ht])
  have hl : Ev (1 ≤ Real.exp |c.D*t|) :=
    .of_forall (Real.one_le_exp (abs_nonneg _))
  ugrow [damp_order c t, he, hl]

theorem sum_damp (x : Hy (V 4)) {p : ℝ} (hp : 0 < p) :
    (∑ j ∈ c.rowsAt x, c.damp (c.coords j x 0) ^ p) ≲[sharp] 1 := by
  have he := h.works.mono (fun hw => hw.sum_damp x hp)
  have hn : Ev (0 ≤ ∑ j ∈ c.rowsAt x, c.damp (c.coords j x 0) ^ p) :=
    .of_forall (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (damp_pos ..).le _)
  have hb := (h.bBound.pow 2).rpow sharp_powers (.const p) (.of_forall hp.le)
    (.of_forall (sq_nonneg _))
  simp only [one_pow, Real.one_rpow] at hb
  ugrow [he, hn, hb]

theorem edge (ht : 1 ≲ t) : Tiny (c.damp t) := by
  rw [tiny_iff]
  intro k
  have hd : Real.log N ≺ |c.D*t| := by ugrow [h.logN_lt, ht]
  have he : Ev ((k:ℝ) * Real.log N + Real.log 2 < |c.D*t|) := by
    ugrow [hd, Freq.huge.log.one_lt]
  filter_upwards [he, Freq.huge.pos] with i hi hp
  have hh := (Real.exp_lt_exp.mpr hi).trans_le (exp_abs_le _)
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hp,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at hh
  rw [abs_of_pos (damp_pos ..), damp, ← div_eq_mul_inv,
    div_lt_iff₀ (Real.cosh_pos _)]
  rarith [hh]

theorem early (ht : ¬ Tiny (c.damp t)) : t ≺ 1 :=
  fun h' => ht (h.edge h')

variable [Later]

/-! ### Mid and buffer -/

theorem dHuge : Huge 2 c.D := by
  rw [← sharp_huge_iff (h.dPos.mono le_of_lt)]
  ugrow [h.dSize, sharp_huge Later.huge.log]

theorem mid_subpow : mid c ≤ subpow := by
  apply Chart.age_le_subpow Later.huge
  ugrow [h.duration, Freq.huge.log.pos, h.mStrict, h.mHuge.pos]

theorem age_subpow (ht : t ≲ 1) : age c t ≤ subpow :=
  (h.age_le_mid ht).trans h.mid_subpow

theorem dSub : c.D ≐ₛ 1 := by
  ugrow [h.dMid, h.mid_subpow, h.dHuge.one_lt]

private theorem buffer_log : Huge 2 (c.D / √(c.m * √c.m)) := by
  have hp : Ev (0 ≤ c.D / √(c.m * √c.m)) := by ugrow [h.dPos]
  apply (sharp_huge_iff hp).mp
  ugrow [sharp_huge h.dHuge, h.mSize, h.mHuge.pos]

theorem buffer_huge : Huge 2 c.buffer := h.buffer_log.exp

theorem buffer_sub : c.buffer ≐ₛ 1 := by
  refine ⟨exp_subpow Freq.huge ?_, by ugrow [h.buffer_huge.one_lt]⟩
  ugrow [h.duration, h.mStrict, h.mHuge.pos, Freq.huge.log.pos]

theorem buffer_strict : 1 ≺[mid c] c.buffer := by
  have hg := h.buffer_huge
  have hm : mid c ≤ Budget.subpow 0 c.buffer := by
    apply Chart.age_le_subpow hg
    simp only [buffer, Real.log_exp, mul_one]
    ugrow [h.mStrict, h.mHuge.pos, h.dPos]
  ugrow [(hg.of_level (Nat.zero_le _)).one_strict, hm]

theorem age_lt_buffer (ht : t ≲ 1) : 1 ≺[age c t] c.buffer := by
  ugrow [h.age_le_mid ht, h.buffer_strict]

/-! ### Windows -/

omit [Later] in
theorem span_size : Int.cast c.span ≐ c.D := by
  have hl : Ev (c.D ≤ (c.span:ℝ)) := .of_forall (Int.le_ceil _)
  have hu : Ev ((c.span:ℝ) < c.D + 1) := .of_forall (Int.ceil_lt_add_one _)
  ugrow [hl, hu, h.logN_lt, h.dPos, Freq.huge.log.one_lt]

theorem window_sub (k : Hy ℤ) : Nat.cast (c.window k).card ≲ₛ 1 := by
  have he : Ev (((c.window k).card:ℝ) = 2 * (c.span:ℝ) + 1) := by
    filter_upwards [h.works] with i hw
    exact_mod_cast hw.card_window k
  ugrow [he, h.span_size, h.dSub]

theorem log_margin : Ev (Real.log c.B ≤ c.D/20) := by
  ugrow [h.log_b, sharp_huge h.dHuge, h.dPos]

theorem rows_mem : Ev (∀ x, ∀ k ∈ c.rowsAt x, c.rowsAt x ⊆ c.window k) := by
  filter_upwards [h.works, h.log_margin] with i hw hb
  exact fun _ _ hk => hw.rows_subset_of_mem hb hk

theorem rows_sub (x : Hy (V 4)) : Nat.cast (c.rowsAt x).card ≲ₛ 1 := by
  have he : Ev (∃ k, c.rowsAt x ⊆ c.window k) := by
    filter_upwards [h.rows_mem] with i hs
    rcases (c.rowsAt x).eq_empty_or_nonempty with hz | ⟨k, hk⟩
    · exact ⟨0, hz ▸ Finset.empty_subset _⟩
    · exact ⟨k, hs _ k hk⟩
  obtain ⟨k, hk⟩ := ev_exists.mp he
  apply Budget.Bound.trans _ (h.window_sub k)
  apply Budget.Bound.of_abs_le
  filter_upwards [hk] with _ hk
  simpa only [Nat.abs_cast, Nat.cast_le] using Finset.card_le_card hk

/-- Window near any fixed compact annulus. -/
theorem window_compact {K : Set (V 4)} (hK : IsCompact K) (h0 : 0 ∉ K) :
    Ev (∀ (x : V 4) (k : ℤ), dy (-k) x ∈ K → c.rowsAt x ⊆ c.window k) := by
  obtain ⟨a, b, hb⟩ := tile_subset_band hK h0
  filter_upwards [h.works, h.log_margin,
    h.dHuge.const_lt (-4*a), h.dHuge.const_lt (4*b)] with i hw hm hl hu
  intro x k hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h0 (by simpa only [Cyl.dy_of_zero] using hx)
  have ht := (hb hx).2
  rw [ell_dy hx0, shift_neg] at ht
  apply hw.rows_subset hm
  exact abs_le.mpr ⟨by rarith [ht.1, hl], by rarith [ht.2, hu]⟩

theorem window_spot :
    Ev (∀ (x : V 4) (k : ℤ), dy (-k) x ∈ spotBand → c.rowsAt x ⊆ c.window k) :=
  h.window_compact isCompact_spotBand (fun h => (spotBand_region h).1 rfl)

theorem period {P : Hy ℕ} (hP : Nat.cast P ≐[sharp] (Real.log N)^3) :
    Ev (2*c.span < (P:ℤ)) := by
  have hn : Ev (0 ≤ (P:ℝ)) := .of_forall (Nat.cast_nonneg _)
  have he : Ev (2*(c.span:ℝ) < (P:ℝ)) := by
    ugrow [hP, hn, sharp_huge Later.huge.log, h.dSize, h.span_size]
  filter_upwards [he] with _ hi
  exact_mod_cast hi

end Valid

/-! ## Reach -/

open Micro

omit [Freq] in
theorem wrap_tx {n : ℕ} {t : ℝ} (ht : |t| < 1/2) (x : V n) :
    wrap (tx t x) = tx t (wrap x) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · have hf : ⌊t + 1/2⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr
        ⟨by rarith [(abs_lt.mp ht).1], by rarith [(abs_lt.mp ht).2]⟩
    simp only [wrap, Pi.sub_apply, grid, tx_zero, hf, Int.cast_zero, sub_zero]
  · simp only [wrap, Pi.sub_apply, grid, tx_succ]

omit [Freq] in
theorem wrap_local {n : ℕ} {x y : V n} (h : ‖y-x‖ + ‖wrap x‖ < 1/2) :
    wrap y = y - x + wrap x := by
  have hw := wrap_eq ((norm_add_le ..).trans_lt h)
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  rw [← hj, ← add_assoc, sub_add_cancel, wrap_grid] at hw
  rwa [← hj, ← add_assoc, sub_add_cancel]

namespace Reach

variable {x z : Hy (V 3)}

theorem of_margin {δ : Hy ℝ} (hp : Ev (0 < δ)) (hm : 1 ≲ₛ δ)
    (hl : Ev (δ ≤ c.barrier (tx t (wrap x)))) : Reach c t x :=
  ⟨by filter_upwards [hp, hl] with _ a b using a.trans_le b, by ugrow [hp, hm, hl]⟩

theorem of_raw (h : Valid c) {δ : Hy ℝ} (hp : Ev (0 < δ)) (hm : 1 ≲ₛ δ)
    (hl : Ev (δ ≤ c.barrier (tx t x))) : Reach c t x := by
  apply of_margin hp hm
  filter_upwards [h.works, hp, hl] with _ hw hp hl
  have he := hw.sp_barrier (hp.trans_le hl).le
  rw [sp_tx] at he
  rwa [wrap_eq (he.trans_lt (by norm_num))]

theorem margin (hr : Reach c t x) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ Ev (δ ≤ 1) ∧ 1 ≲ₛ δ ∧ Ev (δ ≤ c.barrier (tx t (wrap x))) := by
  by_cases ht : Ev (1 ≤ c.barrier (tx t (wrap x)))
  · exact ⟨1, .of_forall zero_lt_one, .of_forall le_rfl, .refl _, ht⟩
  exact ⟨_, hr.1, (ev_not.mpr ht).mono (fun h => (not_le.mp h).le), hr.2,
    .of_forall le_rfl⟩

theorem congr (hr : Reach c t x) (he : Ev (t = s)) (hx : Ev (wrap x = wrap z)) :
    Reach c s z := by
  apply of_margin hr.1 hr.2
  filter_upwards [he, hx] with _ he hx
  rw [he, hx]

theorem grid (hr : Reach c t x) (j : Hy (Λ 3)) : Reach c t (x + grid j) :=
  hr.congr (.of_forall rfl) (.of_forall (wrap_grid x j).symm)

theorem wrapped (hr : Reach c t x) : Reach c t (wrap x) := by
  refine hr.congr (.of_forall rfl) (.of_forall ?_)
  intro
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  conv_rhs => rw [← hj, wrap_grid]

theorem small (hr : Reach c t x) (h : Valid c) : Ev (‖wrap x‖ ≤ 1/32) := by
  filter_upwards [hr.1, h.works] with _ hm hw
  simpa only [sp_tx] using hw.sp_barrier hm.le

theorem launch (h : Valid c)
    (hl : Ev (1/128 ≤ c.B * rad x)) (hu : Ev (c.B * rad x ≤ 1/2)) :
    Reach c t x := by
  apply of_raw h (δ := 1/256) (.of_forall (by intro; norm_num)) (by ugrow [])
  filter_upwards [h.works, hl, hu] using fun _ hw => hw.barrier_launch _

theorem spot (h : Valid c) (j : Hy ℤ) {u : Hy (V 4)}
    (hl : Ev (1/128 ≤ rad u)) (hu : Ev (rad u ≤ 1/2)) :
    let y : Hy (V 4) := c.coords j (dy j u)
    Reach c (y 0) (sp y) ∧
      Ev (|c.D * y 0| ≤ 2 ∧ y 0 ∈ interval ∧ 1/2 ≤ c.damp (y 0) ∧ y ∈ c.zone 0) := by
  intro y
  constructor
  · apply of_raw h (δ := 1/512) (.of_forall (by intro; norm_num)) (by ugrow [])
    filter_upwards [h.works, hl, hu] with _ hw hl hu
    rw [tx_sp]
    exact (hw.launch_spot j hl hu).1
  · have hd : Ev (20 ≤ c.D) := by ugrow [h.logN_lt, h.dPos, Freq.huge.log.one_lt]
    filter_upwards [h.works, hl, hu, hd] with _ hw hl hu hd
    obtain ⟨hm, ht, hg⟩ := hw.launch_spot j hl hu
    have ht' : |y 0| ≤ 1/10 := by
      change |c.D * y 0| ≤ 2 at ht
      rw [abs_mul, abs_of_pos hw.dPos] at ht
      rarith [hd * abs_nonneg (y 0), ht]
    exact ⟨ht, ⟨by rarith [(abs_le.mp ht').1], by rarith [(abs_le.mp ht').2]⟩, hg,
      hw.zone_barrier le_rfl (by rarith [ht']) (le_trans (by norm_num) hm)⟩

theorem zone_interval (hr : Reach c t x) (h : Valid c) (ht : Ev (t ∈ interval)) :
    Ev (tx t (wrap x) ∈ c.zone (1/4)) := by
  filter_upwards [h.works, hr.1, ht] with _ hw hm ht
  exact hw.zone_interval (by rwa [tx_zero]) hm.le

open scoped Topology in
theorem zone_early (hr : Reach c t x) (h : Valid c) (ht : ¬ Tiny (c.damp t)) :
    Ev (c.zone 0 ∈ 𝓝 (tx t (wrap x))) := by
  have he : Ev (|t| < (1+0)/10) := by ugrow [h.early ht]
  filter_upwards [h.works, hr.1, he] with _ hw hm ht
  exact hw.zone_near le_rfl (by rwa [tx_zero]) hm

/-- Stability of reach under halo displacements, including a small
change of time. -/
theorem near [Later] (hr : Reach c t x) (h : Valid c)
    (ht : t-s ≺ₛ 1) (hx : ‖x-z‖ ≺ₛ 1) : Reach c s z := by
  let d : Hy ℝ := c.D * |t-s| + ‖x-z‖
  have hd : d ≺ₛ 1 := by unfold d; ugrow [ht, hx, h.dSub]
  obtain ⟨δ, hp, _, hm, hl⟩ := hr.margin
  have he : Ev (3 * (c.B * d) ≤ δ/2) := by
    ugrow [hp, hm, hd, h.bBound, sharp_le]
  have hn : Ev (‖x-z‖ < 1/4) := by ugrow [hx]
  apply of_margin (δ := δ/2) (by ugrow [hp]) (by ugrow [hm])
  filter_upwards [h.works, hr.small h, hl, he, hn] with _ hw hsm hl he hn
  have heq := wrap_local (x := x) (y := z) (by rw [norm_sub_rev]; rarith [hn, hsm])
  have hb : c.barrier (tx t (wrap x)) - c.barrier (tx s (wrap z)) ≤ 3 * (c.B * d) := by
    apply hw.barrier_sub
    · rw [tx_zero, tx_zero]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [sp_tx, sp_tx, heq,
        show wrap x - (z - x + wrap x) = x - z by abel]
      exact le_add_of_nonneg_left (mul_nonneg hw.dPos.le (abs_nonneg _))
  rarith [hl, he, hb]

end Reach

end Chart
end

/-! ## Dyadic part of the calendar -/

section

open Ultra

theorem mem_blocks {N : ℝ} {i : ℕ} :
    i ∈ blocks N ↔ i ≤ lastBlock N := by
  rw [blocks, Finset.mem_range, Nat.lt_succ_iff]

theorem pow_lastBlock {N : ℝ} (h : 1 ≤ N) :
    (2:ℝ) ^ lastBlock N ∈ Set.Icc (N^3) (N^3 * 2) := by
  have h3 := one_le_pow₀ h (n := 3)
  have hn := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h3
  have he : (2:ℝ) ^ (Real.logb 2 (N^3)) = N^3 :=
    Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le h3)
  rw [lastBlock, ← Real.rpow_natCast (x := (2:ℝ))]
  refine ⟨he.ge.trans ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · apply (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hn).le).trans
    rw [Real.rpow_add_one (by norm_num), he]

variable [Freq]
local notation "N" => Freq.N

theorem lastBlock_size : 2 ^ lastBlock N ≐ N^3 := by
  have he : Ev (N^3 ≤ (2:ℝ) ^ lastBlock N ∧ (2:ℝ) ^ lastBlock N ≤ N^3 * 2) :=
    Freq.huge.one_lt.mono fun h => pow_lastBlock h.le
  ugrow [he, Freq.huge.pos]

theorem block_upper {i : Hy ℕ} (hi : Ev (i ∈ blocks N)) :
    2 ^ i ≲ N ^ 3 := by
  have hu : Ev ((2:ℝ)^i ≤ 2 ^ lastBlock N) :=
    hi.mono fun h => pow_le_pow_right₀ (by norm_num) (mem_blocks.mp h)
  have hl : Ev (1 ≤ (2:ℝ)^i) := .of_forall (one_le_pow₀ (by norm_num))
  ugrow [hu, hl, lastBlock_size]

theorem block_scale {i : Hy ℕ} (hi : Ev (i ∈ blocks N)) :
    Scale (2 ^ i) := by
  have hl : Ev (1 ≤ (2:ℝ)^i) := .of_forall (one_le_pow₀ (by norm_num))
  exact ⟨by ugrow [hl], by ugrow [hl], by ugrow [block_upper hi, Freq.large]⟩

theorem blocks_card : Nat.cast (blocks N).card ≲ₛ 1 := by
  have hu : Ev (((blocks N).card:ℝ) ≤ 3 * Real.log N / Real.log 2 + 2) := by
    filter_upwards [Freq.huge.one_lt] with i h
    rw [blocks, Finset.card_range, lastBlock, Nat.cast_add, Nat.cast_one]
    have he := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
      (one_le_pow₀ h.le (n := 3)))
    simp only [Real.logb, Real.log_pow, Nat.cast_ofNat] at he ⊢
    rarith [he]
  have hn : Ev (0 ≤ ((blocks N).card:ℝ)) := .of_forall (Nat.cast_nonneg _)
  have hb : Real.log N ≲ₛ 1 := Freq.huge.log_subpow
  ugrow [hn, hu, hb, Real.log_pos (by norm_num : (1:ℝ) < 2)]

end

set_option genSizeOf false
set_option genInjectivity false

/-! ## Plain packet sizes

Shorthand for tracking deterministic packets, e.g. by dyad
through the propagation window. We include them here as interface
definitions for cylinder estimates in the wave construction. -/

section

open Ultra

variable [Freq] {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bundle with sup cost. -/
structure Stamp (tight : Prop) (p : Hy ℝ)
    (f : Hy (V n → E)) (A : Hy ℝ) : Prop where
  scale : Scale p
  tame : Tame A
  bundle : Bundle tight p f
  sup (x : Hy (V n)) : ‖f x‖ ≲ₛ A

/-- A bundle with slice cost. -/
structure Slip (tight : Prop) (p : Hy ℝ)
    (f : Hy (V (n+1) → E)) (A : Hy ℝ) : Prop where
  scale : Scale p
  tame : Tame A
  bundle : Bundle tight p f
  slice : Slice subpow f A

/-- A cylinder bundle with sup cost. -/
structure CStamp (tight : Prop) (p : Hy ℝ)
    (f : Hy (V 4 → E)) (A : Hy ℝ) : Prop where
  scale : Scale p
  tame : Tame A
  bundle : CBundle tight p f
  sup (x : Hy (V 4)) : ‖f x‖ ≲ₛ A

/-- A cylinder bundle with slice cost. -/
structure CSlip (tight : Prop) (p : Hy ℝ)
    (f : Hy (V 4 → E)) (A : Hy ℝ) : Prop where
  scale : Scale p
  tame : Tame A
  bundle : CBundle tight p f
  slice : CSlice subpow f A

end

open Ultra

variable [Freq]

/-- Put a bundle with flag/scale `a p` in `b q`:
can just move to a higher scale (up to equivalence)
if we aren't requesting exclusion of low frequencies. -/
structure Widen (a : Prop) (p : Hy ℝ) (b : Prop) (q : Hy ℝ) : Prop where
  scale : Scale q
  le : p ≲ₛ q
  back : b → High q → a ∧ High p ∧ q ≲ₛ p

/-- Put a product of bundles in `c r`:
can request exclusion of low frequencies
if one input does so at an equivalent scale
and the other input has lower scale by a power. -/
structure BandMix (a : Prop) (p : Hy ℝ) (b : Prop) (q : Hy ℝ) (c : Prop) (r : Hy ℝ) :
    Prop where
  scale : Scale r
  le_left : p ≲ₛ r
  le_right : q ≲ₛ r
  back : c → High r →
    (a ∧ High p ∧ r ≲ₛ p ∧ q ≺ₛ p) ∨ (b ∧ High q ∧ r ≲ₛ q ∧ p ≺ₛ q)

variable {a b c d : Prop} {p q r s : Hy ℝ}

namespace Widen

theorem refl (hp : Scale p) : Widen a p a p :=
  ⟨hp, .rfl, fun h h' => ⟨h, h', .rfl⟩⟩

theorem trans (hp : Widen a p b q) (hq : Widen b q c r) : Widen a p c r where
  scale := hq.scale
  le := hp.le.trans hq.le
  back hc hr :=
    let ⟨hb, hqh, hrq⟩ := hq.back hc hr
    let ⟨ha, hph, hqp⟩ := hp.back hb hqh
    ⟨ha, hph, hrq.trans hqp⟩

theorem same (hp : Scale p) (hq : Scale q) (h : p ≐ₛ q) : Widen a p a q :=
  ⟨hq, h.1, fun ha hh => ⟨ha, hh.of_same ⟨h.2, h.1⟩ hp.pos, h.2⟩⟩

theorem flag (hp : Scale p) (h : b → a) : Widen a p b p :=
  ⟨hp, .rfl, fun hb hh => ⟨h hb, hh, .rfl⟩⟩

theorem low (hq : Scale q) (h : p ≲ₛ q) : Widen a p False q :=
  ⟨hq, h, False.elim⟩

theorem bottom (hq : Scale q) (h : p ≲ₛ q) (hb : q ≲ₛ 1) : Widen a p b q :=
  ⟨hq, h, fun _ hh => (hh.large hb).elim⟩

end Widen

namespace BandMix

theorem symm (h : BandMix a p b q c r) : BandMix b q a p c r :=
  ⟨h.scale, h.le_right, h.le_left, fun hc hr => (h.back hc hr).symm⟩

theorem low (hr : Scale r) (hp : p ≲ₛ r) (hq : q ≲ₛ r) : BandMix a p b q False r :=
  ⟨hr, hp, hq, False.elim⟩

theorem bottom (hr : Scale r) (hp : p ≲ₛ r) (hq : q ≲ₛ r) (hb : r ≲ₛ 1) :
    BandMix a p b q c r :=
  ⟨hr, hp, hq, fun _ hh => (hh.large hb).elim⟩

theorem left (hp : Scale p) (h : q ≺ₛ p) : BandMix a p b q a p :=
  ⟨hp, .rfl, h.bound, fun ha hh => .inl ⟨ha, hh, .rfl, h⟩⟩

theorem right (hq : Scale q) (h : p ≺ₛ q) : BandMix a p b q b q :=
  (left hq h).symm

/-- A bottom-scale multiplier on the left is free (including if
the other factor is itself bottom). -/
theorem mul_left (hq : Scale q) (h : p ≲ₛ 1) : BandMix a p b q b q :=
  ⟨hq, h.trans hq.lower, .rfl, fun hb hh => .inr
    ⟨hb, hh, .rfl, fun he => hh.large (he.trans h)⟩⟩

theorem mul_right (hp : Scale p) (h : q ≲ₛ 1) : BandMix a p b q a p :=
  (mul_left hp h).symm

theorem widen (h : BandMix a p b q c r) (w : Widen c r d s) :
    BandMix a p b q d s where
  scale := w.scale
  le_left := h.le_left.trans w.le
  le_right := h.le_right.trans w.le
  back hd hs := by
    obtain ⟨hc, hr, hsr⟩ := w.back hd hs
    rcases h.back hc hr with ⟨ha, hp, hrp, hlo⟩ | ⟨hb, hq, hrq, hlo⟩
    · exact .inl ⟨ha, hp, hsr.trans hrp, hlo⟩
    exact .inr ⟨hb, hq, hsr.trans hrq, hlo⟩

end BandMix

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
