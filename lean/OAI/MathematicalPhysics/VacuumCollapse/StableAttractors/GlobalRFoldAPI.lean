module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalRTrim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The rounded fold

Geometry independent of metric and horizon.

* `Fold` API: a smooth approximation of positive part (`ramp`) rounds
  the corner where the clocks meet, giving a smooth defining function
  (`height`). Its differential along any two clocks is a convex blend of
  their differentials.
* Coordinates on this level set via the *difference* of the clocks as
  radial parameter; in the early geometry, we also get smooth coordinates
  extending off the level set. On the initial-time branch, `launch` and
  `fold` change between the coordinates of the data and of the level set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

open Cyl Set Filter Topology
open scoped Accelerate FastAdditive

namespace Global.Q.Fold

/-! ## The ramp -/

private theorem width_pos : 0 < width := by norm_num [width]

theorem ramp_smooth : ContDiff ℝ (⊤ : ℕ∞) ramp :=
  Fillet.ramp_smooth width

theorem deriv_ramp_mem (x : ℝ) : deriv ramp x ∈ Icc (0 : ℝ) 1 :=
  Fillet.deriv_ramp_mem width x

theorem ramp_eq_zero {x : ℝ} : ramp x = 0 ↔ x ≤ -width :=
  Fillet.ramp_eq_zero width_pos

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x :=
  Fillet.ramp_nonneg width_pos x

/-- Key symmetry: keeps `ramp` exact on the right as well as on the left. -/
theorem ramp_neg (x : ℝ) : ramp (-x) = ramp x - x :=
  Fillet.ramp_neg width x

theorem le_ramp (x : ℝ) : x ≤ ramp x :=
  Fillet.le_ramp width_pos x

theorem ramp_eq_self {x : ℝ} : ramp x = x ↔ width ≤ x :=
  Fillet.ramp_eq_self width_pos

theorem ramp_le_width {x : ℝ} (h : x ≤ width) : ramp x ≤ width :=
  Fillet.ramp_le_width width_pos h

theorem height_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry height) :=
  (contDiff_fst.sub contDiff_const).sub
    (ramp_smooth.comp ((contDiff_fst.sub contDiff_const).sub contDiff_snd))

theorem height_le_left (t τ : ℝ) : height t τ ≤ t - r0 :=
  sub_le_self _ (ramp_nonneg _)

theorem height_le_right (t τ : ℝ) : height t τ ≤ τ :=
  sub_le_comm.mp (le_ramp _)

theorem height_eq_left {t τ : ℝ} : height t τ = t - r0 ↔ t - r0 - τ ≤ -width := by
  rw [height, sub_eq_self, ramp_eq_zero]

theorem height_eq_right {t τ : ℝ} : height t τ = τ ↔ width ≤ t - r0 - τ := by
  rw [height, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_comm, ramp_eq_self]

/-- Differential of height is a convex combination. -/
theorem fderiv_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => height (f y) (g y)) x =
      (1 - deriv ramp (f x - r0 - g x)) • fderiv ℝ f x +
      deriv ramp (f x - r0 - g x) • fderiv ℝ g x := by
  have hf0 := hf.hasFDerivAt.sub_const r0
  have h := (ramp_smooth.differentiable (by simp) (f x - r0 - g x)).hasDerivAt
  refine (hf0.sub (h.comp_hasFDerivAt x (hf0.sub hg.hasFDerivAt))).fderiv.trans ?_
  rw [sub_smul, one_smul, smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]

/-! ## Intrinsic coordinate -/

variable {z x : X 3}

theorem continuous_s : Continuous s :=
  continuous_len.sub continuous_const

theorem len_pos_of_s (hz : -2 < s z) : 0 < len z := by
  rwa [s, lt_sub_iff_add_lt, neg_add_cancel] at hz

theorem s_reg (hz : 0 < len z) : CAt ⊤ s z :=
  (contDiffAt_len (len_pos.mp hz)).sub contDiffAt_const

theorem t_reg (hz : 0 < len z) : CAt ⊤ t z :=
  contDiffAt_const.add (ramp_smooth.contDiffAt.comp z (s_reg hz))

theorem tau_reg (hz : 0 < len z) : CAt ⊤ tau z :=
  ramp_smooth.contDiffAt.comp z (s_reg hz).neg

theorem r_reg (hz : 0 < len z) : CAt ⊤ r z :=
  (t_reg hz).add (tau_reg hz)

theorem early_reg (hz : 0 < len z) : CAt ⊤ early z :=
  X.contDiff_cons.contDiffAt.comp z
    ((tau_reg hz).prodMk ((r_reg hz).smul (contDiffAt_ang (len_pos.mp hz))))

theorem tau_nonneg (z : X 3) : 0 ≤ tau z :=
  ramp_nonneg _

theorem tau_eq_zero : tau z = 0 ↔ width ≤ s z := by
  rw [tau, ramp_eq_zero, neg_le_neg_iff]

theorem t_ge (z : X 3) : r0 ≤ t z :=
  le_add_of_nonneg_right (ramp_nonneg _)

theorem t_eq : t z = r0 ↔ s z ≤ -width := by
  rw [t, add_eq_left, ramp_eq_zero]

theorem r_ge (z : X 3) : r0 ≤ r z :=
  (t_ge z).trans (le_add_of_nonneg_right (tau_nonneg z))

theorem r_pos (z : X 3) : 0 < r z :=
  lt_of_lt_of_le (by norm_num [r0]) (r_ge z)

theorem t_tau (z : X 3) : t z - r0 - tau z = s z := by
  rw [t, tau, ramp_neg, add_sub_cancel_left, sub_sub_cancel]

theorem height_t_tau (z : X 3) : height (t z) (tau z) = 0 := by
  rw [height, t_tau, t, add_sub_cancel_left, sub_self]

theorem early_zero (z : X 3) : early z 0 = tau z :=
  X.cons_zero _ _

theorem len_radial {a : ℝ} (ha : 0 ≤ a) (hz : 0 < len z) : len (a • ang z) = a := by
  rw [len_smul, abs_of_nonneg ha, len_ang (len_pos.mp hz), mul_one]

theorem rad_early (hz : 0 < len z) : rad (early z) = r z := by
  rw [rad, early, X.tail_cons, len_radial (r_pos z).le hz]

theorem t_early (hz : 0 < len z) : EarlySlab.t (early z) = t z := by
  rw [EarlySlab.t, rad_early hz, early_zero, r, add_sub_cancel_right]

theorem ang_early (z : X 3) : ang (X.tail (early z)) = ang z := by
  rw [early, X.tail_cons, ang_smul (r_pos z), ang_ang]

/-! ## Transition from launch -/

theorem launch_reg (hz : 0 < len z) : CAt ⊤ launch z :=
  (contDiffAt_const.add (s_reg hz)).smul (contDiffAt_ang (len_pos.mp hz))

theorem fold_reg (hx : 0 < len x) : CAt ⊤ fold x :=
  ((contDiffAt_const.add (contDiffAt_len (len_pos.mp hx))).sub contDiffAt_const).smul
    (contDiffAt_ang (len_pos.mp hx))

private theorem neg_r0_gt : -2 < -r0 := by norm_num [r0]

theorem len_launch (hz : -r0 ≤ s z) : len (launch z) = r0 + s z :=
  len_radial (neg_le_iff_add_nonneg'.mp hz)
    (len_pos_of_s (neg_r0_gt.trans_le hz))

theorem launch_pos (hz : -r0 < s z) : 0 < len (launch z) := by
  rw [len_launch hz.le]
  exact neg_lt_iff_pos_add'.mp hz

private theorem fold_len_pos (x : X 3) : 0 < 2 + len x - r0 := by
  linarith only [len_nonneg x, neg_r0_gt]

theorem s_fold (hx : 0 < len x) : s (fold x) = len x - r0 := by
  rw [s, fold, len_radial (fold_len_pos x).le hx]
  abel

theorem launch_fold (hx : 0 < len x) : launch (fold x) = x := by
  rw [launch, s_fold hx, add_sub_cancel, fold, ang_smul (fold_len_pos x), ang_ang, len_smul_ang]

theorem fold_launch (hz : -r0 < s z) : fold (launch z) = z := by
  rw [fold, len_launch hz.le, launch, ang_smul (neg_lt_iff_pos_add'.mp hz), ang_ang,
    show 2 + (r0 + s z) - r0 = len z by unfold s; abel, len_smul_ang]

theorem det_launch (hz : -r0 < s z) : (jac launch z).det ≠ 0 := by
  have hz0 := len_pos_of_s (neg_r0_gt.trans hz)
  exact jac_left_det ((fold_reg (launch_pos hz)).differentiableAt (by simp))
    ((launch_reg hz0).differentiableAt (by simp))
    ((continuous_s.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ => fold_launch)

theorem det_fold (hx : 0 < len x) : (jac fold x).det ≠ 0 := by
  have hy : 0 < len (fold x) := by
    rw [fold, len_radial (fold_len_pos x).le hx]
    exact fold_len_pos x
  exact jac_left_det ((launch_reg hy).differentiableAt (by simp))
    ((fold_reg hx).differentiableAt (by simp))
    ((continuous_len.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ => launch_fold)

theorem early_eq (hz : width ≤ s z) : early z = X.cons 0 (launch z) := by
  rw [early, r, t, ramp_eq_self.mpr hz, tau_eq_zero.mpr hz, add_zero]
  rfl

end Global.Q.Fold

namespace EarlySlab
open Global.Q

/-! ## Fold coordinates -/

variable {y : X 4} {z : X 3}

private theorem cont_t : Continuous t :=
  (continuous_len.comp X.continuous_tail).sub (continuous_apply _)

theorem continuous_μ : Continuous μ :=
  Fold.height_smooth.continuous.comp (cont_t.prodMk (continuous_apply _))

theorem continuous_sCoord : Continuous sCoord :=
  (cont_t.sub continuous_const).sub (continuous_apply _)

private theorem time0_reg : CAt ⊤ (· 0) y :=
  (contDiff_apply ℝ ℝ 0).contDiffAt

private theorem t_reg' (hy : 0 < rad y) : CAt ⊤ t y :=
  ((contDiffAt_len (len_pos.mp hy)).comp y X.contDiff_tail.contDiffAt).sub time0_reg

theorem μ_reg (hy : 0 < rad y) : CAt ⊤ μ y :=
  Fold.height_smooth.contDiffAt.comp y ((t_reg' hy).prodMk time0_reg)

theorem label_reg (hy : 0 < rad y) : CAt ⊤ label y :=
  (contDiffAt_const.add (((t_reg' hy).sub contDiffAt_const).sub time0_reg)).smul
    ((contDiffAt_ang (len_pos.mp hy)).comp y X.contDiff_tail.contDiffAt)

theorem foldCoord_reg (hy : 0 < rad y) : CAt ⊤ foldCoord y :=
  X.contDiff_cons.contDiffAt.comp y ((μ_reg hy).prodMk (label_reg hy))

private theorem unfold_r_reg (hy : 0 < rad y) :
    CAt ⊤ (fun z => 2 * z 0 + Fold.r (X.tail z)) y :=
  (contDiffAt_const.mul time0_reg).add ((Fold.r_reg hy).comp y X.contDiff_tail.contDiffAt)

theorem unfoldCoord_reg (hy : 0 < rad y) : CAt ⊤ unfoldCoord y := by
  have tail : CAt ⊤ X.tail y := X.contDiff_tail.contDiffAt
  have h1 := time0_reg.add ((Fold.tau_reg hy).comp y tail)
  have h2 := (unfold_r_reg hy).smul ((contDiffAt_ang (len_pos.mp hy)).comp y tail)
  exact X.contDiff_cons.contDiffAt.comp y (h1.prodMk h2)

theorem μ_early (hz : 0 < len z) : μ (Fold.early z) = 0 := by
  rw [μ, Fold.t_early hz, Fold.early_zero, Fold.height_t_tau]

theorem sCoord_early (hz : 0 < len z) : sCoord (Fold.early z) = Fold.s z := by
  rw [sCoord, Fold.t_early hz, Fold.early_zero, Fold.t_tau]

theorem label_early (hz : 0 < len z) : label (Fold.early z) = z := by
  rw [label, sCoord_early hz, Fold.ang_early, Fold.s, add_sub_cancel, len_smul_ang]

theorem foldCoord_early (hz : 0 < len z) : foldCoord (Fold.early z) = X.cons 0 z := by
  rw [foldCoord, μ_early hz, label_early hz]

theorem unfoldCoord_cons (z : X 3) : unfoldCoord (X.cons 0 z) = Fold.early z := by
  simp only [unfoldCoord, X.cons_zero, X.tail_cons, mul_zero, zero_add, Fold.early]

theorem label_s (hy : 0 < rad y) (hs : -2 < sCoord y) : Fold.s (label y) = sCoord y := by
  rw [Fold.s, label, Fold.len_radial (neg_lt_iff_pos_add'.mp hs).le hy, add_sub_cancel_left]

/-- On the region with valid labels and angles. -/
theorem unfold_fold (hy : 0 < rad y) (hs : -2 < sCoord y) :
    unfoldCoord (foldCoord y) = y := by
  have hμ : μ y = t y - Fold.r0 - Fold.ramp (sCoord y) := rfl
  have ht : μ y + Fold.t (label y) = t y := by
    rw [Fold.t, label_s hy hs, hμ]
    abel
  have hτ : μ y + Fold.tau (label y) = y 0 := by
    rw [Fold.tau, label_s hy hs, Fold.ramp_neg, hμ, sCoord]
    abel
  have hr : 2 * μ y + Fold.r (label y) = len (X.tail y) := by
    rw [two_mul, Fold.r, add_add_add_comm, ht, hτ, t, sub_add_cancel, rad]
  simp only [foldCoord, unfoldCoord, X.cons_zero, X.tail_cons, hτ, hr]
  rw [label, ang_smul (neg_lt_iff_pos_add'.mp hs), ang_ang, len_smul_ang, X.cons_tail]

theorem fold_unfold (hy : 0 < rad y) (hs : 0 < 2 * y 0 + Fold.r (X.tail y)) :
    foldCoord (unfoldCoord y) = y := by
  have hτ : unfoldCoord y 0 = y 0 + Fold.tau (X.tail y) := X.cons_zero _ _
  have hx : X.tail (unfoldCoord y) = (2 * y 0 + Fold.r (X.tail y)) • ang (X.tail y) :=
    X.tail_cons _ _
  have ht : t (unfoldCoord y) = y 0 + Fold.t (X.tail y) := by
    rw [t, hτ, rad, hx, Fold.len_radial hs.le hy, Fold.r, two_mul]
    abel
  have he : sCoord (unfoldCoord y) = Fold.s (X.tail y) := by
    rw [sCoord, hτ, ht, ← Fold.t_tau]
    abel
  have hμ : μ (unfoldCoord y) = y 0 := by
    change _ - Fold.ramp (sCoord (unfoldCoord y)) = _
    rw [he, ht, Fold.t]
    abel
  rw [foldCoord, hμ, label, he, Fold.s, add_sub_cancel, hx, ang_smul hs, ang_ang,
    len_smul_ang, X.cons_tail]

private theorem pos_nhds (hy : 0 < rad y) : ∀ᶠ z in 𝓝 y, 0 < rad z :=
  (continuous_len.comp X.continuous_tail).continuousAt.eventually (lt_mem_nhds hy)

/-- The two identities near the fold. -/
theorem left_fold (hz : 0 < len z) :
    unfoldCoord ∘ foldCoord =ᶠ[𝓝 (Fold.early z)] id := by
  have hy : 0 < rad (Fold.early z) := by rw [Fold.rad_early hz]; exact Fold.r_pos _
  have hs : -2 < sCoord (Fold.early z) := by
    rwa [sCoord_early hz, Fold.s, lt_sub_iff_add_lt, neg_add_cancel]
  filter_upwards [pos_nhds hy, continuous_sCoord.continuousAt.eventually (lt_mem_nhds hs)]
    with y hy hs
  exact unfold_fold hy hs

theorem right_fold (hz : 0 < len z) :
    foldCoord ∘ unfoldCoord =ᶠ[𝓝 (X.cons 0 z)] id := by
  have hy : 0 < rad (X.cons 0 z) := by rw [rad, X.tail_cons]; exact hz
  have hs : 0 < 2 * X.cons 0 z 0 + Fold.r (X.tail (X.cons 0 z)) := by
    rw [X.cons_zero, mul_zero, zero_add]
    exact Fold.r_pos _
  filter_upwards [pos_nhds hy, (unfold_r_reg hy).continuousAt.eventually (lt_mem_nhds hs)]
    with y hy hs
  exact fold_unfold hy hs

end EarlySlab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
