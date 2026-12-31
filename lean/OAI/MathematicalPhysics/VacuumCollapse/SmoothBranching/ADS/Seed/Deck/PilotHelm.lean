module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APISlab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bend.APIBend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steering the outer bend

To enter the exit construction (ADS exit) with caps produced on
our slab (ADS seed), we use a bent seam and recut coordinates.
Instead of working on separate horizontal and bent problems, we
can bend *after* filling our full slab; gates will ensure validity
of the overlap with the exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith RealLinear
open Filter Set Matrix Exit
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Soft bending -/

namespace Corner

def force (x : ℝ) := Real.smoothTransition (1000 * x)
def rise (x : ℝ) := ∫ y in (0 : ℝ)..x, force y
def bias := 0.001 - rise 0.001
def soft (x : ℝ) := rise (x + bias)

lemma smooth_force : ContDiff ℝ ∞ force :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

lemma bound_force (x) : force x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma rise' (x) : HasDerivAt rise (force x) x :=
  (smooth_force.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma soft' (x) : HasDerivAt soft (force (x + bias)) x :=
  .comp_add_const _ _ (rise' _)

lemma smooth_soft : ContDiff ℝ ∞ soft := by
  rw [contDiff_infty_iff_deriv, show deriv soft = _ from funext (fun x => (soft' x).deriv)]
  exact ⟨fun x => (soft' x).differentiableAt,
    smooth_force.comp (contDiff_id.add contDiff_const)⟩

lemma rise_zero : rise 0 = 0 := intervalIntegral.integral_same

lemma mean {x y : ℝ} (h : x ≤ y) : ∃ c ∈ Icc x y,
    rise y - rise x = force c * (y - x) := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨x, ⟨le_rfl, le_rfl⟩, by simp⟩
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun x _ => (rise' x).continuousAt.continuousWithinAt) (fun x _ => rise' x)
  exact ⟨c, Ioo_subset_Icc_self hc, (div_eq_iff (sub_pos.mpr h).ne').mp e.symm⟩

lemma diff {x y : ℝ} (h : x ≤ y) : rise y - rise x ∈ Icc 0 (y - x) := by
  obtain ⟨c, _, e⟩ := mean h
  rw [e]
  exact ⟨mul_nonneg (bound_force c).1 (sub_nonneg.mpr h),
    mul_le_of_le_one_left (sub_nonneg.mpr h) (bound_force c).2⟩

lemma bound_bias : bias ∈ Icc 0 0.001 := by
  unfold bias
  rlinear [diff (show (0 : ℝ) ≤ 0.001 by rlinear), rise_zero]

lemma soft_low {x : ℝ} (h : x ≤ -0.001) : soft x = 0 := by
  obtain ⟨c, hc, e⟩ := mean (show x + bias ≤ 0 by rlinear [h, bound_bias])
  have : force c = 0 := Real.smoothTransition.zero_of_nonpos (by rlinear [hc])
  rw [this, zero_mul, rise_zero] at e
  unfold soft; rlinear [e]

lemma soft_high {x : ℝ} (h : 0.001 ≤ x) : soft x = x := by
  obtain ⟨c, hc, e⟩ := mean (show 0.001 ≤ x + bias by rlinear [h, bound_bias])
  have : force c = 1 := Real.smoothTransition.one_of_one_le (by rlinear [hc])
  rw [this, one_mul] at e
  unfold soft; rlinear (expand := [bias]) [e]

lemma soft_bound (x : ℝ) : soft x ∈ Icc (max 0 x) (max 0 (x + 0.001)) := by
  rcases le_total x (-0.001) with l | l
  · rlinear [l, soft_low l]
  rcases le_total 0.001 x with u | u
  · rlinear [u, soft_high u]
  rlinear (expand := [soft]) [diff (add_le_add_left l bias), diff (add_le_add_left u bias),
    soft_low le_rfl, soft_high le_rfl]

end Corner

/-! ## Recut coordinates -/

variable (D : Deck)

/-- Bent bottom graph. -/
def cut (r : ℝ) : ℝ :=
  D.bottom r + Corner.soft (0.99 * r - 0.523 - D.bottom r)

def recut (x : V 4) : V 4 := tx (D.T x - D.cut (R x)) (sp x)

/-- Bent to base coordinates. -/
def shift (p : V 4) : V 4 := tx (p 0 + D.cut (R p)) (sp p)

def uncut (p : V 4) : V 4 := D.unBase (D.shift p)

def rim : ℝ := 0.523 / 1.99

lemma R_tx (t : ℝ) (x : V 3) : R (tx t x) = rad x := congrArg rad (sp_tx ..)

lemma R_cont : Continuous R := continuous_rad.comp continuous_sp

lemma R_nonneg (x : V 4) : 0 ≤ R x := rad_nonneg _

lemma recut_t (x) : D.recut x 0 = D.T x - D.cut (R x) := rfl

lemma sp_recut (x) : sp (D.recut x) = sp x := sp_tx ..

lemma R_recut (x) : R (D.recut x) = R x := congrArg rad (D.sp_recut x)

lemma sp_uncut (p) : sp (D.uncut p) = sp p := by
  rw [uncut, unBase, sp_tx, shift, sp_tx]

lemma R_uncut (p) : R (D.uncut p) = R p := congrArg rad (D.sp_uncut p)

lemma cut_bound (r) :
    D.cut r ∈ Icc (max (D.bottom r) (0.99 * r - 0.523))
      (max (D.bottom r) (0.99 * r - 0.522)) := by
  unfold cut; rlinear [Corner.soft_bound (0.99 * r - 0.523 - D.bottom r)]

lemma bottom_le (r) : D.bottom r ≤ D.cut r := (le_max_left ..).trans (D.cut_bound r).1

lemma cut_low {r} (h : 0.99 * r - 0.522 ≤ D.bottom r) : D.cut r = D.bottom r := by
  rlinear [h, D.cut_bound r]

structure SetUp : Prop extends D.Good, D.Geometry

lemma Good.setUp [SlabAPI] {D : Deck} (h : D.Good) : D.SetUp := ⟨h, h.geometry⟩

variable {D} {x p : V 4} {r : ℝ}
namespace SetUp
open SmoothBranching.Extensions
variable (d : D.SetUp)
include d

lemma bound_a : D.a ∈ Ioo 0.16 0.17 := by
  have : 0 < 4 + D.cap := by unfold cap; rlinear [d.delta]
  unfold a; rw [mem_Ioo, ← one_div, lt_div_iff₀ this, div_lt_iff₀ this]
  unfold cap; rlinear [d.delta]

lemma hyp_pos (r : ℝ) : 0 < r ^ 2 + D.a ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (by rlinear [d.bound_a]) _)

lemma bottom_neg (r : ℝ) : D.bottom r < -0.32 := by
  have : D.a ≤ √(r ^ 2 + D.a ^ 2) := Real.le_sqrt_of_sq_le (by rlinear [sq_nonneg r])
  unfold bottom; rlinear [this, d.bound_a]

lemma bottom_lt (r : ℝ) : D.bottom r + r < -0.16 := by
  have : r ≤ √(r ^ 2 + D.a ^ 2) := Real.le_sqrt_of_sq_le (by rlinear [sq_nonneg D.a])
  unfold bottom; rlinear [this, d.bound_a]

lemma cut_high (hr : 0.22 ≤ r) : D.cut r = 0.99 * r - 0.523 := by
  unfold cut; rw [Corner.soft_high (by rlinear [hr, d.bottom_neg r])]; rlinear

lemma cut_neg (hr : r ≤ 0.29) : D.cut r < -0.23 := by
  rlinear [D.cut_bound r, d.bottom_neg r, hr]

lemma cut_rim (r : ℝ) :
    (D.cut r + r ≤ 0 ↔ r ≤ rim) ∧ (D.cut r + r < 0 ↔ r < rim) := by
  unfold rim
  rcases le_total 0.22 r with l | l
  · rw [d.cut_high l]; rlinear
  · rlinear [D.cut_bound r, d.bottom_lt r, l]

lemma top_bound (hr : 0 ≤ r) : D.top r + r ∈ Icc D.ε (2 * D.ε) := by
  have e := d.eps.1.le
  have u : √(r ^ 2 + D.ε ^ 2) ≤ r + D.ε :=
    Real.sqrt_le_iff.mpr ⟨add_nonneg hr e, by rarith [hr * e]⟩
  have l : r ≤ √(r ^ 2 + D.ε ^ 2) := Real.le_sqrt_of_sq_le (by rlinear [sq_nonneg D.ε])
  unfold top; rlinear [u, l]

lemma cd_bottom : ContDiff ℝ ∞ D.bottom :=
  contDiff_const.sub (((contDiff_id.pow 2).add contDiff_const).sqrt
    fun r => (d.hyp_pos r).ne')

lemma cd_cut : ContDiff ℝ ∞ D.cut :=
  d.cd_bottom.add (Corner.smooth_soft.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).sub d.cd_bottom))

lemma cd_cut_rad : ContDiff ℝ ∞ (fun x : V 3 => D.cut (rad x)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases ne_or_eq x 0 with h | rfl
  · exact d.cd_cut.contDiffAt.comp x (contDiffAt_rad h)
  have h : ContDiff ℝ ∞ (fun x : V 3 => D.bottom (rad x)) :=
    contDiff_const.sub ((contDiff_sq_rad.add contDiff_const).sqrt fun x => (d.hyp_pos _).ne')
  apply h.contDiffAt.congr_of_eventuallyEq
  have l : 0.99 * rad (0 : V 3) - 0.522 < D.bottom (rad (0 : V 3)) := by
    rw [rad_zero, bottom, zero_pow (by decide), zero_add, Real.sqrt_sq_eq_abs]
    rlinear [d.bound_a]
  filter_upwards [((continuous_const.mul continuous_rad).sub continuous_const).continuousAt
    |>.eventually_lt h.continuous.continuousAt l] with x hx
  exact D.cut_low hx.le

lemma cd_shift : ContDiff ℝ ∞ D.shift :=
  ((contDiff_apply ..).add (d.cd_cut_rad.comp contDiff_sp)).tx contDiff_sp

lemma cd_recut : ContDiff ℝ ∞ D.recut :=
  (d.cd_T.sub (d.cd_cut_rad.comp contDiff_sp)).tx contDiff_sp

lemma cd_unBase : ContDiff ℝ ∞ D.unBase :=
  contDiff_iff_contDiffAt.mpr fun y => d.base_unBase y ▸ (d.base (D.unBase y)).cd_inv

lemma cd_uncut : ContDiff ℝ ∞ D.uncut := d.cd_unBase.comp d.cd_shift

lemma base_uncut (p) : D.base (D.uncut p) = D.shift p := d.base_unBase _

lemma T_uncut (p) : D.T (D.uncut p) = p 0 + D.cut (R p) :=
  congrFun (d.base_uncut p) 0

lemma recut_uncut (p) : D.recut (D.uncut p) = p := by
  rw [recut, d.T_uncut, R_uncut, add_sub_cancel_right, sp_uncut, tx_sp]

lemma uncut_recut (x) : D.uncut (D.recut x) = x := by
  rw [uncut, shift, recut_t, sp_recut, R_recut, sub_add_cancel]
  exact (d.base x).eq

omit d in
lemma jac_left {n : ℕ} {f g : V n → V n} {x : V n}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] id) :
    jacmat g (f x) * jacmat f x = 1 := by
  rw [← jacmat_comp (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    h.jacmat_eq, jacmat_id]

omit d in
lemma det_left {n : ℕ} {f g : V n → V n} {x : V n}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] id) : (jacmat f x).det ≠ 0 := by
  have e := congrArg Matrix.det (jac_left hf hg h)
  intro e'
  rw [det_mul, e', mul_zero, det_one] at e
  exact zero_ne_one e

lemma det_recut (x) : (jacmat D.recut x).det ≠ 0 :=
  det_left d.cd_recut.contDiffAt d.cd_uncut.contDiffAt (.of_forall d.uncut_recut)

lemma det_uncut (p) : (jacmat D.uncut p).det ≠ 0 :=
  det_left d.cd_uncut.contDiffAt d.cd_recut.contDiffAt (.of_forall d.recut_uncut)

lemma bottom' (r) :
    HasDerivAt D.bottom (-r / √(r ^ 2 + D.a ^ 2)) r := by
  convert! ((((hasDerivAt_id' r).pow 2).add_const (D.a ^ 2)).sqrt
    (d.hyp_pos r).ne').const_sub (-D.a) using 1
  simp; ring

lemma bottom'_bound (h : r ∈ Icc 0 0.29) :
    -r / √(r ^ 2 + D.a ^ 2) ∈ Icc (-0.99) 0 := by
  have s := Real.sqrt_pos.2 (d.hyp_pos r)
  refine ⟨(le_div_iff₀ s).2 ?_, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.1) s.le⟩
  suffices (10 / 9) * r ≤ √(r ^ 2 + D.a ^ 2) from by rlinear [this, s]
  apply Real.le_sqrt_of_sq_le
  have z : r ≤ 2 * D.a := by rlinear [h, d.bound_a]
  rarith [z * (show 0 ≤ r + 2 * D.a by rlinear [h, d.bound_a]), sq_nonneg r]

lemma cut'_bound (h : r ∈ Icc 0 0.29) :
    deriv D.cut r ∈ Icc (-0.99) 0.99 := by
  let s := -r / √(r ^ 2 + D.a ^ 2)
  have b : HasDerivAt (fun x => 0.99 * x - 0.523 - D.bottom x) (0.99 - s) r := by
    simpa only [mul_one] using! (((hasDerivAt_id' r).const_mul 0.99).sub_const 0.523).sub
      (d.bottom' r)
  let z := 0.99 * r - 0.523 - D.bottom r + Corner.bias
  have u : HasDerivAt D.cut (s + Corner.force z * (0.99-s)) r :=
    (d.bottom' r).add ((Corner.soft' _).comp _ b)
  have hs : s ∈ Icc (-0.99) 0 := d.bottom'_bound h
  have p : 0 ≤ 0.99 - s := by rlinear [hs]
  rw [u.deriv]
  rlinear [hs, mul_nonneg (Corner.bound_force z).1 p,
    mul_le_of_le_one_left p (Corner.bound_force z).2]

lemma diff_cut : Differentiable ℝ D.cut := d.cd_cut.differentiable (by simp)

lemma cut_rad' (x v : V 3) :
    fderiv ℝ (D.cut ∘ rad) x v = deriv D.cut (rad x) * (dir x ⬝ᵥ v) := by
  rcases ne_or_eq x 0 with h | rfl
  · rw [((d.diff_cut _).hasDerivAt.comp_hasFDerivAt x
        (differentiableAt_rad h).hasFDerivAt).fderiv, _root_.smul_apply,
      fderiv_rad h, smul_eq_mul]
  rw [dir_zero, zero_dotProduct, mul_zero]
  let f : V 3 → ℝ := D.cut ∘ rad
  have hf : Differentiable ℝ f := d.cd_cut_rad.differentiable (by simp)
  have e := ((hf _).hasFDerivAt.comp (0 : V 3) (hasFDerivAt_id 0 (𝕜 := ℝ)).neg).fderiv
  rw [show f ∘ (-id) = f by ext x; simp [f], Pi.neg_apply, id_eq, neg_zero] at e
  have h : fderiv ℝ f 0 v = fderiv ℝ f 0 (-v) :=
    DFunLike.congr_fun e v
  rw [map_neg] at h
  change fderiv ℝ f 0 v = _
  rlinear [h]

lemma shift' (p v : V 4) :
    jacmat D.shift p *ᵥ v =
      tx (v 0 + deriv D.cut (R p) * (dir (sp p) ⬝ᵥ sp v)) (sp v) := by
  let π : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have c : Differentiable ℝ (D.cut ∘ (rad (n := 3))) :=
    d.cd_cut_rad.differentiable (by simp)
  have b := (spCLM 3).hasFDerivAt (x := p)
  have e := (txCLE 3).hasFDerivAt.comp p
    ((π.hasFDerivAt.add ((c _).hasFDerivAt.comp p b)).prodMk b)
  rw [jacmat_mulVec]
  have h : fderiv ℝ D.shift p v =
      tx (v 0 + fderiv ℝ (D.cut ∘ rad) (sp p) (sp v)) (sp v) :=
    DFunLike.congr_fun e.fderiv v
  rw [h, d.cut_rad']
  rfl

/-! ## The bent bottom and the slab -/

omit d in
lemma rim_bound : rim ∈ Ioo 0.26 0.27 := by unfold rim; rlinear

lemma lapse_pos (r) : 0 < D.lapse r := by rlinear [d.lapse r]

lemma low_T (x) :
    (D.bottom (R x) ≤ D.T x ↔ 0 ≤ x 0) ∧
    (D.bottom (R x) < D.T x ↔ 0 < x 0) := by
  simp only [T, le_add_iff_nonneg_right, lt_add_iff_pos_right,
    mul_nonneg_iff_of_pos_left (d.lapse_pos _), mul_pos_iff_of_pos_left (d.lapse_pos _),
    and_self]

lemma high_T (x) : D.T x < D.top (R x) ↔ x 0 < 0.25 := by
  rw [← mul_lt_mul_iff_right₀ (d.lapse_pos (R x)) (b := x 0)]
  rlinear (expand := [T, lapse])

lemma low_uncut (p) :
    (0 ≤ p 0 → 0 ≤ D.uncut p 0) ∧
    (0 < p 0 → 0 < D.uncut p 0) := by
  rw [← (d.low_T (D.uncut p)).1, ← (d.low_T (D.uncut p)).2, d.T_uncut, R_uncut]
  rlinear [D.bottom_le (R p)]

lemma upper_strict (hp : 0 ≤ p 0) (h : D.T (D.uncut p) + R p ≤ 0) :
    D.uncut p ∈ slab ∧ R p ≤ rim ∧ D.uncut p 0 < 0.25 := by
  have hr : R p ≤ rim := (d.cut_rim _).1.mp (by rlinear [d.T_uncut p, h, hp])
  have hu : D.uncut p 0 < 0.25 := by
    rw [← d.high_T, R_uncut]
    rlinear [h, d.top_bound (R_nonneg p), d.eps]
  have : R (D.uncut p) ≤ 0.29 := by rlinear [D.R_uncut p, hr, rim_bound]
  exact ⟨⟨⟨(d.low_uncut p).1 hp, hu.le⟩, this⟩, hr, hu⟩

lemma bottom_slab (hp : p 0 = 0) (hr : R p ≤ rim) : D.uncut p ∈ slab :=
  (d.upper_strict hp.ge (by rw [d.T_uncut, hp, zero_add]; exact (d.cut_rim _).1.mpr hr)).1

lemma bottom_cases (hp : p 0 = 0) :
    D.uncut p 0 = 0 ∨ D.gate 0.01 (D.uncut p) ≤ -0.022 := by
  rcases (D.bottom_le (R p)).eq_or_lt with e | e
  · left
    rlinear [d.low_T (D.uncut p), show D.T (D.uncut p) = D.bottom (R (D.uncut p)) by
      rw [d.T_uncut, R_uncut, hp, zero_add, e]]
  · right
    rw [gate, phase, d.T_uncut, hp, R_uncut]
    rlinear [e, D.cut_bound (R p)]

lemma edge_crossover (hp : p 0 = 0) (hr : R p = rim) :
    0 < D.uncut p 0 := by
  rw [← (d.low_T (D.uncut p)).2, R_uncut, d.T_uncut, hp, zero_add]
  rlinear [hr, d.cut_rim (R p), d.bottom_lt (R p)]

end SetUp

/-! ## Seam radius -/

section
variable (D)

def weight (r : ℝ) := (D.cut r ^ 2 - r ^ 2) / 2

/-- Compact bottom coordinate to native radius. -/
def radius (r : ℝ) := r / D.weight r

def clock (r : ℝ) := -D.cut r / D.weight r - 4

def notch (s : ℝ) := Classical.epsilon fun r => r ∈ Ico 0 rim ∧ D.radius r = s

def bend : Bend where
  origin := D.cap
  anchor := 2 - D.δ / 2
  index := D.notch
  beta := D.clock ∘ D.notch
  esc := D.native ∘ D.uncut

end

namespace SetUp
variable (d : D.SetUp) {s : ℝ}
include d

omit d in lemma rim_pos : 0 < rim := by rlinear [rim_bound]

omit d in lemma rim_lt : rim < 0.29 := by rlinear [rim_bound]

lemma cd_weight : ContDiff ℝ ∞ D.weight :=
  ((d.cd_cut.pow 2).sub (contDiff_id.pow 2)).div_const _

lemma weight_rim : D.weight rim = 0 := by
  have : D.cut rim = -rim := by rlinear [d.cut_rim rim]
  rw [weight, this, neg_sq, sub_self, zero_div]

lemma weight_sign (hr : r ∈ Icc 0 0.29) :
    (0 ≤ D.weight r ↔ r ≤ rim) ∧ (0 < D.weight r ↔ r < rim) := by
  have e : D.weight r = ((r - D.cut r) / 2) * (-(D.cut r + r)) := by unfold weight; rarith
  have a : 0 < (r - D.cut r) / 2 := by rlinear [hr, d.cut_neg hr.2]
  rw [e, mul_nonneg_iff_of_pos_left a, mul_pos_iff_of_pos_left a]
  rlinear [d.cut_rim r]

lemma weight_pos (hr : r ∈ Ico 0 rim) : 0 < D.weight r :=
  (d.weight_sign ⟨hr.1, (hr.2.trans rim_lt).le⟩).2.mpr hr.2

lemma omg_bottom (hp : p 0 = 0) : D.omg (D.uncut p) = D.weight (R p) := by
  rw [omg, R_uncut, d.T_uncut, hp, zero_add, weight]

lemma cd_radius (hr : r ∈ Ico 0 rim) : ContDiffAt ℝ ∞ D.radius r :=
  contDiffAt_id.div d.cd_weight.contDiffAt (d.weight_pos hr).ne'

lemma cd_clock (hr : r ∈ Ico 0 rim) : ContDiffAt ℝ ∞ D.clock r :=
  (d.cd_cut.contDiffAt.neg.div d.cd_weight.contDiffAt
    (d.weight_pos hr).ne').sub contDiffAt_const

lemma weight' (r : ℝ) :
    HasDerivAt D.weight (D.cut r * deriv D.cut r - r) r := by
  convert! (((d.diff_cut r).hasDerivAt.pow 2).sub ((hasDerivAt_id' r).pow 2)).div_const 2 using 1
  simp; rarith

lemma radius'_pos (hr : r ∈ Ico 0 rim) : 0 < deriv D.radius r := by
  have w := d.weight_pos hr
  have e : HasDerivAt D.radius _ r := (hasDerivAt_id' _).div (d.weight' _) w.ne'
  rw [e.deriv]
  refine div_pos ?_ (pow_pos w _)
  change 0 < 1 * D.weight r - r * _
  have t : D.cut r + r < 0 := (d.cut_rim _).2.mpr hr.2
  have s : -1 ≤ deriv D.cut r :=
    le_trans (by rlinear) (d.cut'_bound ⟨hr.1, (hr.2.trans rim_lt).le⟩).1
  have c : D.cut r ≤ 0 := by rlinear [t, hr]
  unfold weight; rarith [t * t, s * c * hr.1]

lemma radius_mono : StrictMonoOn D.radius (Ico 0 rim) :=
  strictMonoOn_of_deriv_pos (convex_Ico ..)
    (fun _ h => (d.cd_radius h).continuousAt.continuousWithinAt)
    (fun _ h => d.radius'_pos (interior_subset h))

lemma notch_spec (hs : 0 ≤ s) : D.notch s ∈ Ico 0 rim ∧ D.radius (D.notch s) = s := by
  apply Classical.epsilon_spec (p := fun r => r ∈ Ico 0 rim ∧ D.radius r = s)
  let f := fun r => r - s * D.weight r
  have hf : Continuous f := continuous_id.sub (continuous_const.mul d.cd_weight.continuous)
  have a : f 0 ≤ 0 := sub_nonpos.mpr (mul_nonneg hs (d.weight_pos ⟨le_rfl, rim_pos⟩).le)
  have b : 0 < f rim := by
    dsimp [f]; rw [d.weight_rim, mul_zero, sub_zero]; exact rim_pos
  obtain ⟨r, ⟨hr, ur⟩, e⟩ := intermediate_value_Icc rim_pos.le hf.continuousOn ⟨a, b.le⟩
  have h : r ∈ Ico 0 rim := ⟨hr, lt_of_le_of_ne ur (by rintro rfl; exact b.ne' e)⟩
  exact ⟨r, h, (div_eq_iff (d.weight_pos h).ne').2 (sub_eq_zero.mp e)⟩

lemma radius_nonneg (hr : r ∈ Ico 0 rim) : 0 ≤ D.radius r :=
  div_nonneg hr.1 (d.weight_pos hr).le

lemma notch_radius (hr : r ∈ Ico 0 rim) : D.notch (D.radius r) = r :=
  let h := d.notch_spec (d.radius_nonneg hr)
  d.radius_mono.injOn h.1 hr h.2

lemma notch_zero : D.notch 0 = 0 := by
  simpa only [radius, zero_div] using d.notch_radius ⟨le_rfl, rim_pos⟩

lemma notch_mono : StrictMonoOn D.notch (Ici 0) := by
  intro s hs t ht h
  rw [← d.radius_mono.lt_iff_lt (d.notch_spec hs).1 (d.notch_spec ht).1,
    (d.notch_spec hs).2, (d.notch_spec ht).2]
  exact h

lemma notch_pos (hs : 0 < s) : D.notch s ∈ Ioo 0 rim :=
  ⟨d.notch_zero ▸ d.notch_mono self_mem_Ici hs.le hs, (d.notch_spec hs.le).1.2⟩

lemma notch_cont : ContinuousOn D.notch (Ici 0) := by
  have h : Ico 0 rim ⊆ D.notch '' Ici 0 := fun r hr =>
    ⟨_, d.radius_nonneg hr, d.notch_radius hr⟩
  intro s hs
  rcases (show 0 ≤ s from hs).eq_or_lt with rfl | l
  · apply d.notch_mono.continuousWithinAt_right_of_image_mem_nhdsWithin self_mem_nhdsWithin
    rw [d.notch_zero]
    exact mem_of_superset (Ico_mem_nhdsGE rim_pos) h
  · obtain ⟨a, b⟩ := d.notch_pos l
    exact (d.notch_mono.continuousAt_of_image_mem_nhds (Ici_mem_nhds l)
      (mem_of_superset (Ico_mem_nhds a b) h)).continuousWithinAt

lemma cd_notch (hs : 0 < s) : ContDiffAt ℝ ∞ D.notch s := by
  let e : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := D.radius
      invFun := D.notch
      source := Ioo 0 rim
      target := Ioi 0
      map_source' := fun _ h => div_pos h.1 (d.weight_pos (Ioo_subset_Ico_self h))
      map_target' := fun _ h => d.notch_pos h
      left_inv' := fun _ h => d.notch_radius (Ioo_subset_Ico_self h)
      right_inv' := fun _ h => (d.notch_spec (le_of_lt h)).2
      open_source := isOpen_Ioo
      open_target := isOpen_Ioi
      continuousOn_toFun := fun _ h =>
        (d.cd_radius (Ioo_subset_Ico_self h)).continuousAt.continuousWithinAt
      continuousOn_invFun := d.notch_cont.mono Ioi_subset_Ici_self }

  have h := (d.notch_spec hs.le).1
  exact e.contDiffAt_symm_deriv (d.radius'_pos h).ne' hs
    ((d.cd_radius h).differentiableAt (by simp)).hasDerivAt (d.cd_radius h)

lemma notch_lim : Tendsto D.notch atTop (𝓝 rim) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have h : max b 0 ∈ Ico 0 rim := by rlinear [hb, rim_pos]
    filter_upwards [eventually_gt_atTop (D.radius (max b 0))] with s hs
    have p := d.radius_nonneg h
    have l := d.notch_mono p (p.trans hs.le) hs
    rw [d.notch_radius h] at l
    exact lt_of_le_of_lt (le_max_left ..) l
  · exact fun b hb => (eventually_ge_atTop 0).mono
      fun _ hs => (d.notch_spec hs).1.2.trans hb

lemma origin_bound : D.cap ∈ Ico 1.99 2 := by unfold cap; rlinear [d.delta]

lemma anchor_bound : D.bend.anchor ∈ Ioo 1.99 2 := by
  change 2-D.δ / 2 ∈ _; rlinear [d.delta]

lemma anchor_pos : 0 < D.bend.anchor := by rlinear [d.anchor_bound]

lemma cd_beta (h : 0 < s) : ContDiffAt ℝ ∞ D.bend.beta s :=
  (d.cd_clock (d.notch_spec h.le).1).comp _ (d.cd_notch h)

lemma clock'_pos (hr : r ∈ Ico 0.23 rim) : 0 < deriv D.clock r := by
  have w := d.weight_pos (r := r) (by rlinear [hr])
  have l : deriv D.cut r = 0.99 := by
    have e : D.cut =ᶠ[𝓝 r] fun s => 0.99 * s - 0.523 :=
      (eventually_ge_nhds (show 0.22 < r by rlinear [hr])).mono (fun _ h => d.cut_high h)
    rw [e.deriv_eq, (((hasDerivAt_id' r).const_mul 0.99).sub_const 0.523).deriv, mul_one]
  have e : HasDerivAt D.clock _ r :=
    ((d.diff_cut r).hasDerivAt.neg.div (d.weight' r) w.ne').sub_const 4
  rw [e.deriv]
  apply div_pos _ (pow_pos w _)
  have s : 0 < deriv D.cut r := by rlinear [l]
  have p : 0 < r := by rlinear [hr]
  have c : D.cut r < 0 := by rlinear [p, d.cut_rim r, hr]
  change 0 < -deriv D.cut r * D.weight r - -D.cut r * _
  unfold weight; rarith [c * p, c * c * s, p * p * s]

lemma beta_late : ∃ A, StrictMonoOn D.bend.beta (Ici A) := by
  have m : StrictMonoOn D.clock (Ico 0.23 rim) :=
    strictMonoOn_of_deriv_pos (convex_Ico ..)
      (fun _ h => (d.cd_clock (by rlinear [h])).continuousAt.continuousWithinAt)
      (fun _ h => d.clock'_pos (interior_subset h))
  obtain ⟨A, ha⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and
    (d.notch_lim.eventually (eventually_ge_nhds (show 0.23 < rim by rlinear [rim_bound]))))
  have b t (ht : A ≤ t) : D.notch t ∈ Ico 0.23 rim :=
    ⟨(ha t ht).2, (d.notch_spec (ha t ht).1).1.2⟩
  exact ⟨A, fun _ hx _ hy h => m (b _ hx) (b _ hy)
    (d.notch_mono (ha _ hx).1 (ha _ hy).1 h)⟩

/-! ## Seats and the exterior chart -/

variable {y : V 3}

lemma seat_rad (y) : rad (D.bend.seat3 y) = D.notch (rad y) := by
  change rad (D.notch (rad y) • dir y) = _
  rcases ne_or_eq y 0 with h | rfl
  · rw [rad_smul, rad_dir h, mul_one, abs_of_nonneg (d.notch_spec (rad_nonneg y)).1.1]
  · simp only [rad_zero, d.notch_zero, zero_smul]

lemma seat_R (y) : R (D.bend.seat y) = D.notch (rad y) :=
  (R_tx ..).trans (d.seat_rad y)

lemma esc_seat (y) : D.bend.esc (D.bend.seat y) = D.bend.outer y := by
  have h := d.notch_spec (rad_nonneg y)
  have t : D.bend.seat y 0 = 0 := rfl
  change D.native (D.uncut (D.bend.seat y)) = _
  rw [native, d.omg_bottom t, d.T_uncut, d.seat_R, t, zero_add,
    sp_uncut, Bend.seat, sp_tx]
  have e : (D.weight (D.notch (rad y)))⁻¹ * D.notch (rad y) = rad y := by
    rw [mul_comm, ← div_eq_mul_inv]; exact h.2
  change tx _ (_ • D.notch (rad y) • dir y) = _
  rw [smul_smul, e, rad_smul_dir]
  rfl

lemma cd_esc (h : 0 < D.omg (D.uncut p)) : ContDiffAt ℝ ∞ D.bend.esc p :=
  (d.native h.ne').cd.comp p d.cd_uncut.contDiffAt

lemma det_esc (h : 0 < D.omg (D.uncut p)) : (jacmat D.bend.esc p).det ≠ 0 := by
  change (jacmat (D.native ∘ D.uncut) p).det ≠ 0
  have a := d.native h.ne'
  rw [jacmat_comp (a.cd.differentiableAt (by simp))
    (d.cd_uncut.differentiable (by simp) _), det_mul]
  exact mul_ne_zero a.det (d.det_uncut p)

def nativeTime (r T : ℝ) := -T / ((T ^ 2-r ^ 2) / 2) - 4

omit d in
lemma nativeTime' {T : ℝ} (h : 0 < (T ^ 2-r ^ 2) / 2) :
    ∃ c > 0, HasDerivAt (nativeTime r) c T := by
  refine ⟨_, ?_, (((hasDerivAt_id' T).neg).div
    ((((hasDerivAt_id' T).pow 2).sub_const (r ^ 2)).div_const 2) h.ne').sub_const 4⟩
  apply div_pos _ (pow_pos h _)
  simp; rarith [h, sq_nonneg r]

omit d in
lemma nativeTime_mono (hr : 0 ≤ r) : StrictMonoOn (nativeTime r) (Iio (-r)) := by
  have a (t) (h : t < -r) : 0 < (t ^ 2-r ^ 2) / 2 := by
    rarith [h * (show t < r by rlinear [h, hr])]
  apply strictMonoOn_of_deriv_pos (convex_Iio _)
  · intro t h
    obtain ⟨_, _, ht⟩ := nativeTime' (a t h)
    exact ht.continuousAt.continuousWithinAt
  · intro t h
    obtain ⟨_, l, ht⟩ := nativeTime' (a t (show t ∈ Iio (-r) from interior_subset h))
    rwa [ht.deriv]

lemma esc_time (p) :
    D.bend.esc p 0 = nativeTime (R p) (p 0 + D.cut (R p)) := by
  change D.native (D.uncut p) 0 = _
  rw [native, tx_zero, omg, R_uncut, d.T_uncut, nativeTime]

lemma esc_pd {t} {y : V 3} (h : 0 < D.omg (D.uncut (tx t y))) :
    0 < pd 0 D.bend.esc (tx t y) 0 := by
  let π : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have z : HasDerivAt (fun s => D.bend.esc (tx s y) 0)
      (pd 0 D.bend.esc (tx t y) 0) t :=
    π.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_tx_left ((d.cd_esc h).differentiableAt (by simp)))
  simp only [d.esc_time, R_tx, tx_zero] at z
  rw [omg, R_uncut, d.T_uncut, tx_zero, R_tx] at h
  obtain ⟨_, l, b⟩ := nativeTime' h
  rwa [z.unique (HasDerivAt.comp_add_const _ _ b)]

lemma seat_slab (y) : D.uncut (D.bend.seat y) ∈ slab :=
  d.bottom_slab rfl (by rw [d.seat_R]; exact (d.notch_spec (rad_nonneg y)).1.2.le)

lemma seat_physical (y) : D.Physical (D.uncut (D.bend.seat y)) := by
  have t : D.bend.seat y 0 = 0 := rfl
  have h := (d.notch_spec (rad_nonneg y)).1
  rw [Physical, d.omg_bottom t, d.T_uncut, t, zero_add, d.seat_R]
  exact ⟨by rlinear [d.cut_rim (D.notch (rad y)), h], d.weight_pos h⟩

lemma seat_ret (y) :
    D.ret (D.uncut (D.bend.seat y)) = D.bend.beta (rad y) - rad y := by
  rw [d.ret (d.seat_physical y)]
  change D.bend.esc (D.bend.seat y) 0 - R (D.bend.esc (D.bend.seat y)) = _
  rw [d.esc_seat, Bend.outer, tx_zero, R_tx]

omit d in
lemma exists_rad (hs : 0 ≤ s) : ∃ y : V 3, rad y = s := by
  refine ⟨Pi.single 0 s, ?_⟩
  rw [rad, single_dotProduct, Pi.single_eq_same, ← sq, Real.sqrt_sq hs]

lemma clock_lower (hr : r ∈ Ico 0 rim) : D.cap ≤ D.clock r := by
  obtain ⟨y, rfl⟩ := exists_rad hr.1
  have e := congrFun (d.ground.floor_eq y) 0
  rw [native, tx_zero, omg, T, tx_zero, mul_zero, add_zero, R_tx, tx_zero] at e
  rw [← e]
  apply (nativeTime_mono hr.1).monotoneOn _ _ (D.bottom_le _)
  · rlinear [d.bottom_lt (rad y)]
  · rlinear [d.cut_rim (rad y), hr]

lemma beta_lower (hs : 0 ≤ s) : D.cap ≤ D.bend.beta s :=
  d.clock_lower (d.notch_spec hs).1

lemma beta_gap (hs : 0 ≤ s) :
    D.bend.beta s - s = ((D.notch s - D.cut (D.notch s)) / 2)⁻¹ - 4 := by
  obtain ⟨y, rfl⟩ := exists_rad hs
  have t : D.bend.seat y 0 = 0 := rfl
  rw [← d.seat_ret, ret, Deck.p, d.T_uncut, t, zero_add, R_uncut, d.seat_R]

lemma beta_bound (hs : D.bend.anchor ≤ s) : D.bend.beta s ∈ Icc D.cap (10 * s) := by
  have p := d.anchor_pos.le.trans hs
  have m := (d.notch_spec p).1
  have l : 0.1 ≤ (D.notch s - D.cut (D.notch s)) / 2 := by
    rlinear [m, d.cut_neg (m.2.trans rim_lt).le]
  have e := one_div_le_one_div_of_le (by rlinear) l
  rw [one_div] at e
  rlinear [hs, d.anchor_bound, d.beta_lower p, d.beta_gap p, e]

lemma seat_label (y) :
    D.bend.beta (rad y) - rad y > -4 ∧
    label (D.bend.beta (rad y) - rad y) = D.phase (D.uncut (D.bend.seat y)) := by
  rw [← d.seat_ret]
  apply d.label_ret
  unfold Deck.p
  rlinear [(d.seat_physical y).1, R_nonneg (D.uncut (D.bend.seat y))]

omit d in
lemma label_mono : StrictMonoOn label (Ioi (-4)) := by
  intro s hs t _ l
  have h := div_lt_div_of_pos_left (show (0 : ℝ) < 2 by rlinear)
    (show 0 < 4 + s by rlinear [hs]) (show 4 + s < 4 + t by rlinear [l])
  unfold label; rlinear [h]

omit d in
lemma label_zero : label 0 = 0 := by unfold label; rlinear

lemma horizontal (h : rad y ≤ 2.03) : D.uncut (D.bend.seat y) 0 = 0 := by
  have l : -0.05 ≤ D.bend.beta (rad y) - rad y := by
    rlinear [h, d.beta_lower (rad_nonneg y), d.origin_bound]
  have a := d.seat_label y
  have b : -0.01 < label (-0.05) := by unfold label; rlinear
  have c := label_mono.monotoneOn (by rlinear) a.1 l
  rlinear (expand := [gate]) [a, b, c, d.bottom_cases (p := D.bend.seat y) rfl,
    R_nonneg (D.uncut (D.bend.seat y))]

lemma floor_seat (h : D.uncut (D.bend.seat y) 0 = 0) :
    D.bend.beta (rad y) = D.cap ∧ D.floor (D.bend.seat3 y) = y := by
  have e : D.native (D.uncut (D.bend.seat y)) = _ := d.esc_seat y
  rw [← tx_sp (D.uncut _), h, sp_uncut, Bend.seat, sp_tx, d.ground.floor_eq, Bend.outer] at e
  exact ⟨congrFun e.symm 0, by simpa only [sp_tx] using congrArg sp e⟩

lemma beta_flat : ∀ᶠ s in 𝓝 D.bend.anchor, D.bend.beta s = D.cap := by
  filter_upwards [Icc_mem_nhds d.anchor_pos
    (show D.bend.anchor < 2.03 by rlinear [d.anchor_bound])] with s h
  obtain ⟨y, rfl⟩ := exists_rad h.1
  exact (d.floor_seat (d.horizontal h.2)).1

lemma cd_seat3 (h : rad y < 2.03) : ContDiffAt ℝ ∞ D.bend.seat3 y := by
  have a := (d.ground.chart (D.bend.seat3 y)).cd_inv
  rw [(d.floor_seat (d.horizontal h.le)).2] at a
  apply a.congr_of_eventuallyEq
  filter_upwards [continuous_rad.continuousAt.eventually (eventually_le_nhds h)] with z hz
  have b := (d.ground.chart (D.bend.seat3 z)).eq
  rw [(d.floor_seat (d.horizontal hz)).2] at b
  exact b.symm

lemma det_seat3 (h : rad y < 2.03) : (jacmat D.bend.seat3 y).det ≠ 0 := by
  apply det_left (d.cd_seat3 h) (d.ground.chart _).cd
  filter_upwards [continuous_rad.continuousAt.eventually (eventually_le_nhds h)] with z hz
  exact (d.floor_seat (d.horizontal hz)).2

lemma anchor_label : label (-D.δ / 2) ∈ Ioo (-0.01) 0 := by
  have h : -D.δ / 2 ∈ Ioi (-4) := by rlinear [d.delta]
  have a := label_mono (by rlinear) h (show -0.05 < -D.δ / 2 by rlinear [d.delta])
  have b := label_mono h (by rlinear) (show -D.δ / 2 < 0 by rlinear [d.delta])
  rlinear (expand := [label]) [a, b]

lemma seam_phase (h : D.bend.anchor ≤ rad y) :
    D.phase (D.uncut (D.bend.seat y)) ≤ label (-D.δ / 2) := by
  rcases d.bottom_cases (p := D.bend.seat y) rfl with l | l
  · obtain ⟨a, b⟩ := d.seat_label y
    rw [← b]
    apply label_mono.monotoneOn a (by rlinear [d.delta])
    rw [(d.floor_seat l).1]
    change 2-D.δ / 2 ≤ _ at h
    unfold cap; rlinear [h]
  · unfold gate at l
    rlinear [l, R_nonneg (D.uncut (D.bend.seat y)), d.anchor_label]

lemma label_half : 0 < label (D.δ / 2) := by
  rw [← label_zero]
  apply label_mono
  all_goals rlinear [d.delta]

lemma seam_early (h : D.bend.anchor ≤ rad y) : D.uncut (D.bend.seat y) ∈ D.early :=
  ⟨d.seat_slab y, (d.seam_phase h).trans (d.anchor_label.2.trans d.label_half).le⟩

end SetUp

/-! ## Sleeve and the early collar -/

def sleeve (D : Deck) : Sleeve where
  early := rim⁻¹ - 4
  map := D.recut ∘ D.dock
  factor := fun q => (D.factor (D.dock q) * R (D.dock q))⁻¹

namespace SetUp
variable (d : D.SetUp) {q : V 4}

/- The chart facts on the sleeve use a fixed-size harbor,
not the pulse-dependent slab sector. -/

lemma sleeve_bound (D : Deck) : D.sleeve.early ∈ Ioo (-0.2) (-0.1) := by
  change rim⁻¹ - 4 ∈ _; unfold rim; rlinear

lemma collar_harbor (h : q ∈ D.sleeve.Collar 0.005) : q ∈ harbor 2 := by
  change |q 0 - D.sleeve.early| < _ ∧ |zed q| < _ at h
  change q 0 ∈ Ioo (-2) 2 ∧ zed q ∈ _
  rlinear [h, sleeve_bound D]

include d

lemma uncut_map (q) : D.uncut (D.sleeve.map q) = D.dock q := d.uncut_recut _

lemma cd_dock (h : q ∈ harbor 2) : ContDiffAt ℝ ∞ D.dock q := by
  obtain ⟨m, e⟩ := d.dock h
  exact e ▸ (d.port m).cd_inv

lemma cd_map (h : q ∈ harbor 2) : ContDiffAt ℝ ∞ D.sleeve.map q :=
  d.cd_recut.contDiffAt.comp q (d.cd_dock h)

lemma regular (h : q ∈ harbor 2) : D.sleeve.Regular ∞ q := by
  have b := (d.dock h).1.1
  have p := mul_pos (d.factor_pos (D.dock q)) b
  have a : ContDiffAt ℝ ∞ R (D.dock q) :=
    (contDiffAt_rad (rad_pos_iff.mp b)).comp _ contDiff_sp.contDiffAt
  exact ⟨d.cd_map h,
    ((d.cd_factor.contDiffAt.mul a).comp _ (d.cd_dock h)).inv p.ne', inv_pos.mpr p⟩

lemma omg_dock (h : q ∈ harbor 2) : D.omg (D.dock q) = zed q * R (D.dock q) := by
  obtain ⟨m, e⟩ := d.dock h
  have v := d.port_v m
  rw [e] at v
  exact (div_eq_iff m.1.ne').mp v.symm

lemma esc_sleeve (h : q ∈ harbor 2) (pos : 0 < zed q) :
    D.bend.esc (D.sleeve.map q) = Align.ef q ∧
    DifferentiableAt ℝ D.bend.esc (D.sleeve.map q) := by
  obtain ⟨m, e⟩ := d.dock h
  have p : 0 < D.omg (D.dock q) := by rw [d.omg_dock h]; exact mul_pos pos m.1
  refine ⟨?_, (d.cd_esc (by rwa [d.uncut_map])).differentiableAt (by simp)⟩
  change D.native (D.uncut _) = _
  rw [d.uncut_map, ← d.link m p, e]

lemma sleeve_port (h : x ∈ D.domain) :
    D.sleeve.map (D.port x) = D.recut x :=
  congrArg D.recut (d.port h).eq

lemma seam_port (y) :
    D.port (D.uncut (D.bend.seat y)) =
      plot (D.bend.beta (rad y) - rad y) (rad y)⁻¹ y := by
  have p := (d.seat_physical y).2
  have m : sp (D.native (D.uncut (D.bend.seat y))) = y := by
    change sp (D.bend.esc _) = _
    rw [d.esc_seat, Bend.outer, sp_tx]
  rw [native, sp_tx] at m
  have a := congrArg rad m
  have b := congrArg dir m
  rw [dir_smul (inv_pos.mpr p)] at b
  rw [port, d.seat_ret, plot, b]
  suffices e : D.depth (D.uncut (D.bend.seat y)) = (rad y)⁻¹ by rw [e]
  rw [← a, rad_smul, abs_of_pos (inv_pos.mpr p), mul_comm, ← div_eq_mul_inv, inv_div]
  rfl

lemma seam_sleeve {y} (h : D.bend.anchor ≤ rad y) :
    D.bend.seat y =
      D.sleeve.map (plot (D.bend.beta (rad y) - rad y) (rad y)⁻¹ y) := by
  rw [← d.seam_port, d.sleeve_port (d.early (d.seam_early h)).domain, d.recut_uncut]

lemma beta_lim :
    Tendsto (fun s => D.bend.beta s - s) atTop (𝓝 D.sleeve.early) := by
  have l : Tendsto (fun s => (D.notch s - D.cut (D.notch s)) / 2) atTop (𝓝 rim) := by
    have t : Tendsto (fun s => D.cut (D.notch s)) atTop (𝓝 (D.cut rim)) :=
      d.cd_cut.continuous.continuousAt.tendsto.comp d.notch_lim
    have a := (d.notch_lim.sub t).div_const 2
    rwa [show (rim - D.cut rim) / 2 = rim by rlinear [d.cut_rim rim]] at a
  exact ((l.inv₀ rim_pos.ne').sub_const 4).congr'
    ((eventually_ge_atTop 0).mono fun _ hs => (d.beta_gap hs).symm)

theorem bend_ok (M : Model) (hR : M.R = rim) (hl : M.sl = D.sleeve)
    (h : ∀ y, rad y ≤ rim → tx 0 y ∈ M.K ∧ 0 < M.w (tx 0 y)) :
    D.bend.Ok M where
  origin := show 0 ≤ D.cap by rlinear [d.origin_bound]
  anchor := d.anchor_pos
  index_zero := d.notch_zero
  index_cont := d.notch_cont
  index_mono := d.notch_mono
  index_lim := hR.symm ▸ d.notch_lim
  seat_cd x hx := by
    have : rad x < 2.03 := by rlinear [hx, d.anchor_bound]
    filter_upwards [continuous_rad.continuousAt.eventually (eventually_lt_nhds this)]
      with y hy using d.cd_seat3 hy
  seat_det _ hx := d.det_seat3 (by rlinear [hx, d.anchor_bound])
  flat := d.beta_flat
  bound _ := d.beta_bound
  smooth _ hx := d.cd_beta (d.anchor_pos.trans_le hx)
  mono := d.beta_late
  beta_lim := hl.symm ▸ d.beta_lim
  bottom y hy := h y (hy.2.trans hR.le)
  map _ _ := Eventually.of_forall d.esc_seat
  cd x _ := by
    have a : Continuous (D.omg ∘ D.uncut) :=
      d.cd_omg.continuous.comp d.cd_uncut.continuous
    filter_upwards [a.continuousAt.eventually (eventually_gt_nhds (d.seat_physical x).2)]
      with p hp using d.cd_esc hp
  det x _ := d.det_esc (d.seat_physical x).2
  sign x _ := d.esc_pd (d.seat_physical x).2
  seat_sleeve := by
    rw [hl]
    filter_upwards [eventually_ge_atTop D.bend.anchor] with r hr
    rintro x rfl
    exact d.seam_sleeve hr
  esc_sleeve := by
    rw [hl]
    exact ⟨0.005, by rlinear, fun _ h => d.esc_sleeve (collar_harbor h)⟩

/-! ## The collar in the gate

At the outer edge the recut chart goes strictly through
the bottom; the sleeve stays safely in the early sector.
-/

end SetUp

def sheltered : Set (V 4) :=
  {x | x 0 ∈ Ioo 0 0.25 ∧ R x < 0.27}

lemma sheltered_open : IsOpen sheltered :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter (isOpen_lt R_cont continuous_const)

lemma sheltered_subset : sheltered ⊆ slab :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2.le.trans (by rlinear)⟩

lemma zed_cont : Continuous zed := R_cont.sub continuous_const

lemma harbor_open (u : ℝ) : IsOpen (harbor u) :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter (isOpen_Ioo.preimage zed_cont)

namespace SetUp

variable (d : D.SetUp) {q : V 4}
include d

lemma ret_dock (h : q ∈ harbor 2) : D.ret (D.dock q) = q 0 :=
  congrFun (d.dock h).2 0

lemma phase_dock (h : q ∈ harbor 2) : D.phase (D.dock q) = label (q 0) := by
  rw [← d.ret_dock h]
  exact (d.label_ret (d.dock h).1.2.1).2.symm

lemma base_scri (hz : zed q = 0) :
    D.base (D.dock q) = tx (-(4 + q 0)⁻¹) ((4 + q 0)⁻¹ • sp q) := by
  have b : dir (sp q) = sp q := dir_eq (sub_eq_zero.mp hz)
  simp only [dock, show Align.v q = 0 from hz, zero_div, sub_zero, b, d.base_unBase]

lemma T_scri (hz : zed q = 0) : D.T (D.dock q) = -(4 + q 0)⁻¹ :=
  congrFun (d.base_scri hz) 0

lemma sp_scri (hz : zed q = 0) : sp (D.dock q) = (4 + q 0)⁻¹ • sp q := by
  simpa only [base, sp_tx] using congrArg sp (d.base_scri hz)

lemma R_scri (hz : zed q = 0) (hq : -4 < q 0) :
    R (D.dock q) = (4 + q 0)⁻¹ := by
  have a : rad (sp q) = 1 := sub_eq_zero.mp hz
  have b : 0 < (4 + q 0)⁻¹ := inv_pos.mpr (by rlinear [hq])
  rw [R, d.sp_scri hz, rad_smul, a, mul_one, abs_of_pos b]

lemma sheltered_scri (hz : zed q = 0) (hq : -0.25 ≤ q 0) :
    D.dock q ∈ sheltered := by
  let x := D.dock q
  have r : R x = (4 + q 0)⁻¹ := d.R_scri hz (by rlinear [hq])
  have t : D.T x = - R x := by rw [r]; exact d.T_scri hz
  change x 0 ∈ _ ∧ R x < _
  rw [mem_Ioo, ← (d.low_T x).2, ← d.high_T]
  have a : R x < 0.27 := by
    rw [r, ← one_div, div_lt_iff₀ (by rlinear [hq])]
    rlinear [hq]
  rlinear [a, t, d.top_bound (R_nonneg x), d.eps, d.bottom_lt (R x)]

lemma map_rim (hz : zed q = 0) (hq : q 0 = D.sleeve.early) :
    D.sleeve.map q = tx 0 (rim • sp q) := by
  have l := d.R_scri hz (by rlinear [hq, sleeve_bound D])
  have s : (4 + q 0)⁻¹ = rim := by
    rw [hq, show D.sleeve.early = rim⁻¹ - 4 from rfl, add_sub_cancel, inv_inv]
  change D.recut (D.dock q) = _
  rw [recut, d.sp_scri hz, d.T_scri hz, l, s,
    show -rim - D.cut rim = 0 by rlinear [d.cut_rim rim]]

omit d in lemma plot_z {x : V 3} (hx : x ≠ 0) (u) : zed (plot u 0 x) = 0 := by
  rw [plot, zed, sp_tx, add_zero, one_smul, rad_dir hx, sub_self]

lemma plot_rim {x : V 3} (hx : x ≠ 0) :
    D.sleeve.map (D.sleeve.rim x) = tx 0 (rim • dir x) := by
  rw [Sleeve.rim, d.map_rim (plot_z hx _) rfl, plot, sp_tx, add_zero, one_smul]

omit d in
lemma label_rim (D : Deck) : label D.sleeve.early < -0.025 := by
  change label (rim⁻¹ - 4) < _; unfold rim label; rlinear

/- A safely placed sleeve collar. -/

structure Safe (D : Deck) (q : V 4) : Prop where
  harbor : q ∈ harbor 2
  sheltered : D.dock q ∈ sheltered
  phase : D.phase (D.dock q) < -0.025

lemma safe_rim (hz : zed q = 0) (hq : q 0 = D.sleeve.early) : Safe D q := by
  have b := sleeve_bound D
  have m : q ∈ harbor 2 := by
    change q 0 ∈ _ ∧ zed q ∈ _
    rlinear [hz, hq, b]
  refine ⟨m, d.sheltered_scri hz (by rlinear [hq, b]), ?_⟩
  rw [d.phase_dock m, hq]
  exact label_rim D

lemma safe_nhd (h : Safe D q) : ∀ᶠ q' in 𝓝 q, Safe D q' := by
  have a := (d.cd_dock h.harbor).continuousAt
  filter_upwards [(harbor_open _).mem_nhds h.harbor, a (sheltered_open.mem_nhds h.sheltered),
    (d.continuous_phase.continuousAt.comp a) (gt_mem_nhds h.phase)] with q i j k
  exact ⟨i, j, k⟩

lemma safe_side (h : Safe D q) : D.side (D.dock q) < 0 := by
  rw [d.side_lt (by rlinear), gate]
  rlinear [h.phase, h.sheltered.2]

lemma safe_early (h : Safe D q) : D.dock q ∈ D.early :=
  ⟨sheltered_subset h.sheltered, by rlinear [h.phase, d.label_half]⟩

omit d in
lemma collar_of_rim {P : V 4 → Prop}
    (h : ∀ q, zed q = 0 → q 0 = D.sleeve.early → ∀ᶠ q' in 𝓝 q, P q') :
    ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ q ∈ D.sleeve.Collar ρ, P q := by
  let f (q : V 4) := max |q 0 - D.sleeve.early| |zed q|
  have c : Continuous f := ((continuous_apply 0).sub continuous_const).abs.max zed_cont.abs
  have pos : ∀ q ∈ Metric.closedBall 0 3 \ interior {q | P q}, 0 < f q := by
    intro q hq
    by_contra! l
    unfold f at l
    exact hq.2 (mem_interior_iff_mem_nhds.mpr (h q (by rlinear [l]) (by rlinear [l])))
  obtain ⟨a, a0, b⟩ := ((isCompact_closedBall ..).diff isOpen_interior).exists_forall_le'
    c.continuousOn pos
  filter_upwards [eventually_le_nhds a0, eventually_le_nhds (show (0 : ℝ) < 1 by rlinear)] with ρ l u
  rintro q ⟨t, z⟩
  have m : q ∈ Metric.closedBall 0 3 := by
    rw [mem_closedBall_zero_iff, ← tx_sp q, norm_tx, Real.norm_eq_abs]
    unfold zed at z
    rlinear [z, t, u, sleeve_bound D, norm_le_rad (sp q)]
  have e : f q < a := by unfold f; rlinear [t, z, l]
  exact interior_subset (show q ∈ interior {q | P q} from
    by_contra fun n => e.not_ge (b q ⟨m, n⟩))

lemma collar_safe : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ q ∈ D.sleeve.Collar ρ, Safe D q :=
  collar_of_rim fun _ hz hq => d.safe_nhd (d.safe_rim hz hq)

end SetUp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck
