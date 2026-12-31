module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardPlace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Dilation charts

Outward convention on both chambers. Essentially an API for `Chart.Basic`
with the sign on time reversed; also an API for the resulting closed zones
used in matching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PRS
open SmoothBranching.Extensions

open Cyl _root_.Set Real _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

@[simp] theorem taus_zero (x : V 4) : taus x 0 = -x 0 := rfl

@[simp] theorem sp_taus (x : V 4) : sp (taus x) = sp x := sp_tx ..

@[simp] theorem taus_tx (t : ℝ) (x : V 3) : taus (tx t x) = tx (-t) x := by
  rw [taus, sp_tx, tx_zero]

@[simp] theorem taus_taus (x : V 4) : taus (taus x) = x := by
  rw [taus, sp_taus, taus_zero, neg_neg, tx_sp]

theorem taus_add (x y : V 4) : taus (x + y) = taus x + taus y := by
  rw [taus, taus, taus, Pi.add_apply, neg_add, sp_add, tx_add]

theorem taus_smul (a : ℝ) (x : V 4) : taus (a • x) = a • taus x := by
  rw [taus, taus, Pi.smul_apply, smul_eq_mul, ← mul_neg, sp_smul, tx_smul]

def tausMat : Mat 4 4 := Matrix.diagonal (tx (-1) 1)

theorem tausMat_mulVec (x : V 4) : tausMat *ᵥ x = taus x := by
  ext i
  rw [tausMat, Matrix.mulVec_diagonal]
  cases i using Fin.cases
  · rw [tx_zero, neg_one_mul, taus_zero]
  · rw [tx_succ, Pi.one_apply, one_mul, taus, tx_succ]; rfl

theorem tausMat_sq : tausMat * tausMat = 1 :=
  Matrix.ext_iff_mulVec.mpr fun x => by
    rw [← Matrix.mulVec_mulVec, tausMat_mulVec, tausMat_mulVec, taus_taus, Matrix.one_mulVec]

theorem tausMat_det : tausMat.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det tausMat_sq
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

def tausCLM : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap { toFun := taus, map_add' := taus_add, map_smul' := taus_smul }

theorem contDiff_taus : ContDiff ℝ ∞ taus := tausCLM.contDiff

theorem jacmat_taus (x : V 4) : jacmat taus x = tausMat :=
  Matrix.ext_iff_mulVec.mpr fun v => by
    rw [jacmat_mulVec, tausMat_mulVec]
    exact DFunLike.congr_fun tausCLM.hasFDerivAt.fderiv v

variable {b : Bool} {x y : V 4}

theorem putAt_mem (b : Bool) (y : V 4) : putAt b y ∈ port b := into_mem ..

theorem putAt_ne (b : Bool) (y : V 4) : putAt b y ≠ 0 := into_ne _ _

@[simp] theorem getAt_putAt (b : Bool) (y : V 4) : getAt b (putAt b y) = y := by
  rw [getAt, putAt, outof_into, taus_taus]

theorem putAt_getAt (hx : x ∈ port b) : putAt b (getAt b x) = x := by
  rw [putAt, getAt, taus_taus, into_outof hx]

theorem putAt_injective (b : Bool) : Function.Injective (putAt b) :=
  Function.LeftInverse.injective (getAt_putAt b)

theorem contDiff_putAt (b : Bool) : ContDiff ℝ ∞ (putAt b) :=
  (contDiff_into b).comp contDiff_taus

theorem contDiffAt_getAt (hx : x ∈ port b) : ContDiffAt ℝ ∞ (getAt b) x :=
  contDiff_taus.contDiffAt.comp x (contDiffAt_outof hx)

theorem isOpenMap_putAt (b : Bool) : IsOpenMap (putAt b) := by
  intro s hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y, hy, rfl⟩
  have hx := putAt_mem b y
  rw [← getAt_putAt b y] at hy
  filter_upwards [(isOpen_port b).mem_nhds hx,
      (contDiffAt_getAt hx).continuousAt (hs.mem_nhds hy)] with z hz hz'
  exact ⟨_, hz', putAt_getAt hz⟩

theorem jac_putAt (b : Bool) (y : V 4) :
    jacmat (putAt b) y = jacmat (into b) (taus y) * tausMat := by
  rw [← jacmat_taus y]
  exact jacmat_comp (diff_into b _) (contDiff_taus.differentiable (by simp) _)

theorem jac_putAt_det (b : Bool) (y : V 4) : (jacmat (putAt b) y).det ≠ 0 := by
  rw [jac_putAt, Matrix.det_mul]
  exact mul_ne_zero (jac_into_det _ _) tausMat_det

theorem contDiff_putJac (b : Bool) : ContDiff ℝ ∞ (putJac b) :=
  (contDiff_apply ℝ ℝ 0).neg.exp.smul (contDiff_iff_contDiffAt.mpr fun _ =>
    (contDiff_putAt b).contDiffAt.jacmat (by simp))

theorem putJac_det (b : Bool) (y : V 4) : (putJac b y).det ≠ 0 := by
  rw [putJac, Matrix.det_smul]
  exact mul_ne_zero (by positivity) (jac_putAt_det _ _)

/-! ## Dilation and the metric -/

theorem putAt_shift (b : Bool) (y : V 4) (a : ℝ) :
    putAt b (y + tx a 0) = exp a • putAt b y := by
  rw [putAt, taus_add, taus_tx, into_shift, neg_neg, putAt]

theorem putAt_dy (b : Bool) (y : V 4) (p : ℤ) :
    putAt b (y + tx (shift p) 0) = dy p (putAt b y) := by
  rw [putAt_shift, exp_shift, dy]

theorem getAt_exp_smul (hx : x ∈ port b) (a : ℝ) :
    getAt b (exp a • x) = getAt b x + tx a 0 := by
  rw [← putAt_getAt hx, ← putAt_shift, getAt_putAt, getAt_putAt]

theorem getAt_dy (hx : x ∈ port b) (p : ℤ) :
    getAt b (dy p x) = getAt b x + tx (shift p) 0 := by
  rw [dy, ← exp_shift, getAt_exp_smul hx]

theorem jac_putAt_shift (b : Bool) (y : V 4) (a : ℝ) :
    jacmat (putAt b) (y + tx a 0) = exp a • jacmat (putAt b) y := by
  ext i j
  have h : pd j (putAt b) (y + tx a 0) = exp a • pd j (putAt b) y := by
    rw [← pd_const_smul, show exp a • putAt b = (fun v => putAt b (v + tx a 0))
          from funext fun v => (putAt_shift ..).symm]
    rw [pd, pd, fderiv_comp_add_right]
  exact congrFun h i

theorem putJac_shift (b : Bool) (y : V 4) (a : ℝ) : putJac b (y + tx a 0) = putJac b y := by
  rw [putJac, Pi.add_apply, tx_zero, jac_putAt_shift, smul_smul, ← exp_add,
    neg_add, add_assoc, neg_add_cancel, add_zero, putJac]

theorem gout_symm (b : Bool) (g : Fabric) (y : V 4) : (gout b g y).IsSymm :=
  (met_symm _ _).pull _

theorem pull_putAt (b : Bool) (g : Fabric) (y : V 4) :
    Coord.pullback (putAt b) (met g) y = exp (2 * y 0) • gout b g y := by
  rw [gout, putJac, pull_smul, smul_smul, sq, ← exp_add, ← exp_add,
    show 2 * y 0 + (-y 0 + -y 0) = 0 by ring, exp_zero, one_smul, Coord.pullback]

theorem gout_eq (b : Bool) (g : Fabric) (y : V 4) :
    gout b g y = pull (gi (face b g) (taus y)) tausMat := by
  apply smul_right_injective _ (exp_pos (2 * y 0)).ne'
  dsimp only
  rw [← pull_putAt, Coord.pullback, jac_putAt, putAt, pull_mul, pull_into, taus_zero,
    neg_mul_neg, smul_pull]

theorem gout_shift (b : Bool) (g : Fabric) (y : V 4) (a : ℝ) :
    gout b g (y + tx a 0) = gout b (fun x => g (exp a • x)) y := by
  rw [gout, putAt_shift, putJac_shift]
  rfl

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Echo.gout {p : ℕ} {g : Fabric} (h : Echo p g) (b : Bool) (y : V 4) :
    gout b g (y + tx (shift p) 0) = gout b g y := by
  rw [gout_shift]
  refine congrArg (fun g => SmoothBranching.PRS.gout b g y) ?_
  funext x
  rw [exp_shift]
  exact h x

/-! ## Zones -/

variable {r s a : ℝ} {p : ℤ}

theorem mem_zone :
    x ∈ zone b r ↔ x ∈ port b ∧ rad (sp (getAt b x)) ≤ r := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [getAt_putAt]
    exact ⟨putAt_mem .., hy⟩
  · exact fun h => ⟨_, h.2, putAt_getAt h.1⟩

theorem putAt_mem_zone : putAt b y ∈ zone b r ↔ rad (sp y) ≤ r := by
  rw [mem_zone, getAt_putAt, and_iff_right (putAt_mem ..)]

theorem into_mem_zone : into b y ∈ zone b r ↔ rad (sp y) ≤ r := by
  rw [mem_zone, getAt, outof_into, sp_taus, and_iff_right (into_mem ..)]

theorem zone_port : zone b r ⊆ port b :=
  fun _ h => (mem_zone.mp h).1

theorem zone_subset : zone b r ⊆ X :=
  zone_port.trans (port_subset b)

theorem zone_mono (b : Bool) (h : r ≤ s) : zone b r ⊆ zone b s := by
  rintro _ ⟨y, hy : rad (sp y) ≤ r, rfl⟩
  exact putAt_mem_zone.mpr (hy.trans h)

theorem zone_cover (hx : x ≠ 0) : ∃ b, x ∈ zone b 0.125 := by
  simpa only [mem_zone, getAt, sp_taus] using own_exists hx

theorem zone_other_dual (hr : 0 < r) :
    putAt b y ∈ zone (!b) r ↔ Mirror.dual r ≤ rad (sp y) := by
  rw [putAt, mem_zone, getAt, sp_taus, other_le_dual hr, sp_taus]

theorem zone_other (hr : r ∈ Icc 0.110 0.1425) :
    putAt b y ∈ zone (!b) r ↔ 0.125^2 / r ≤ rad (sp y) := by
  rw [putAt, mem_zone, getAt, sp_taus, other_le hr, sp_taus]

theorem putAt_collar (b : Bool) (hy : rad (sp y) ∈ Icc 0.110 0.1425) :
    putAt (!b) (tx (y 0 + rI (sp y)) ((0.125^2 / rad (sp y)^2) • sp y)) = putAt b y := by
  rw [← sp_taus y] at hy
  have he := into_other b (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hy.1))
  rw [across_collar hy, taus_zero, sp_taus] at he
  rw [putAt, taus_tx, neg_add]
  exact he

theorem putAt_rim (b : Bool) (hy : rad (sp y) = 0.125) :
    putAt b y = tx 0 (exp (y 0) • sp y) := by
  rw [putAt, into_rim b (by rw [sp_taus, hy]), sp_taus, taus_zero, neg_neg]

theorem putAt_axis (b : Bool) (t : ℝ) :
    putAt b (tx t 0) = tx (if b then exp t else -exp t) 0 := by
  rw [putAt, taus_tx, into_axis, neg_neg]

theorem zone_inter (b : Bool) (r : ℝ) (hs : s ∈ Icc 0.110 0.1425) :
    zone b r ∩ zone (!b) s =
      into b '' {z | 0.125^2 / s ≤ rad (sp z) ∧ rad (sp z) ≤ r} := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hb⟩
    refine ⟨taus y, ?_, rfl⟩
    rw [mem_ofPred, sp_taus]
    exact ⟨(zone_other hs).mp hb, hy⟩
  · rintro ⟨z, ⟨hs', hr⟩, rfl⟩
    refine ⟨into_mem_zone.mpr hr, ?_⟩
    rw [mem_zone, getAt, sp_taus, other_le hs]
    exact hs'

theorem seam_eq :
    ofI '' {z | 0.125^2 / 0.13 ≤ rad (sp z) ∧ rad (sp z) ≤ 0.13} =
      zone false 0.13 ∩ zone true 0.13 :=
  (zone_inter false _ (s := 0.13) (by constructor <;> norm_num)).symm

theorem smul_mem_zone (ha : 0 < a) :
    a • x ∈ zone b r ↔ x ∈ zone b r := by
  rw [mem_zone, mem_zone, smul_mem_port _ ha]
  by_cases hx : x ∈ port b
  · rw [← exp_log ha, getAt_exp_smul hx, sp_add, sp_tx, add_zero]
  · simp [hx]

theorem dy_mem_zone : dy p x ∈ zone b r ↔ x ∈ zone b r :=
  smul_mem_zone (by positivity)

private theorem putAt_isOpen (b : Bool) (r : ℝ) :
    IsOpen (putAt b '' {y | rad (sp y) < r}) :=
  isOpenMap_putAt b _ (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const)

theorem putAt_nhds (b : Bool) (hy : rad (sp y) < r) : zone b r ∈ 𝓝 (putAt b y) :=
  mem_of_superset ((putAt_isOpen b r).mem_nhds ⟨_, hy, rfl⟩)
    (image_mono fun z (h : rad (sp z) < r) => h.le)

theorem zone_nhds (h : x ∈ zone b r) (hr : r < s) : zone b s ∈ 𝓝 x := by
  obtain ⟨y, hy, rfl⟩ := h
  exact putAt_nhds b (lt_of_le_of_lt hy hr)

theorem isOpen_diff_zone (b : Bool) (r : ℝ) : IsOpen (X \ zone b r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, hz⟩
  by_cases hp : x ∈ port b
  · let U := {y : V 4 | r < rad (sp y)}
    have ho : IsOpen U := isOpen_lt continuous_const (continuous_rad.comp continuous_sp)
    have hm : x ∈ putAt b '' U :=
      ⟨_, lt_of_not_ge (fun h => hz (mem_zone.mpr ⟨hp, h⟩)), putAt_getAt hp⟩
    apply mem_of_superset ((isOpenMap_putAt b U ho).mem_nhds hm)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨putAt_ne _ _, putAt_mem_zone.not.mpr (not_le.mpr hy)⟩
  · obtain ⟨c, y, -, rfl⟩ := zone_cover hx
    have hc : b = !c := by
      have : b ≠ c := fun h => hp (h ▸ putAt_mem c y)
      cases b <;> cases c <;> first | rfl | contradiction
    subst b
    let s := max r 1
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hy : rad (sp y) < Mirror.dual s :=
      lt_of_not_ge fun h => hp (zone_port ((zone_other_dual hs).mpr h))
    apply mem_of_superset ((putAt_isOpen c (Mirror.dual s)).mem_nhds ⟨_, hy, rfl⟩)
    rintro _ ⟨z, hz', rfl⟩
    change rad (sp z) < Mirror.dual s at hz'
    refine ⟨putAt_ne _ _, fun h => hz'.not_ge ?_⟩
    exact (zone_other_dual hs).mp (zone_mono _ (le_max_left _ _) h)

end PRS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
