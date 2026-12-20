module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Plan

/-!
# Statistics

S (total), D (projected), B (pairing defect), E (envelope), M (moment),
Q4 (fourth moment). Also GG and gg: energies of optimizer and center.
We prove the basic covariance formulas for e and b, and bounds
including from the sharp estimate.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss Room Arena.Valid
open scoped Fast

universe u v w

section avg

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [Zero X]
  (μ : Measure X) [Nice μ] {f g : X → ℝ}

theorem amono (h : ∀ x, f x ≤ g x)
    (hf : Pleasant f := by fun_prop) (hg : Pleasant g := by fun_prop) :
    avg μ f ≤ avg μ g := avg_mono hf hg h

theorem abs_amono (h : ∀ x, |f x| ≤ g x)
    (hf : Pleasant f := by fun_prop) (hg : Pleasant g := by fun_prop) :
    |avg μ f| ≤ avg μ g :=
  (abs_avg_le hf).trans (amono μ h)

theorem ann (h : ∀ x, 0 ≤ f x)
    (hf : Pleasant f := by fun_prop) : 0 ≤ avg μ f := avg_nonneg hf h

theorem ann2 (hf : Pleasant f := by fun_prop) : 0 ≤ avg μ (fun x => f x ^ 2) :=
  ann μ fun _ => sq_nonneg _

theorem acs {a b : X → ℝ} (h : ∀ x, f x ≤ a x * b x)
    (hf : Pleasant f := by fun_prop)
    (ha : Pleasant a := by fun_prop) (hb : Pleasant b := by fun_prop) :
    avg μ f ≤ Real.sqrt (avg μ (fun x => a x ^ 2)) * Real.sqrt (avg μ (fun x => b x ^ 2)) := by
  apply (amono μ h).trans
  rw [← Real.sqrt_mul (ann2 μ ha)]
  exact Real.le_sqrt_of_sq_le (avg_cs ha hb)

theorem abs_acs {a b : X → ℝ} (h : ∀ x, |f x| ≤ a x * b x)
    (hf : Pleasant f := by fun_prop)
    (ha : Pleasant a := by fun_prop) (hb : Pleasant b := by fun_prop) :
    |avg μ f| ≤ Real.sqrt (avg μ (fun x => a x ^ 2)) * Real.sqrt (avg μ (fun x => b x ^ 2)) :=
  (abs_avg_le hf).trans (acs μ h)

theorem arms [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Pleasant f := by fun_prop) :
    avg μ f ≤ Real.sqrt (avg μ (fun x => f x ^ 2)) :=
  Real.le_sqrt_of_sq_le (avg_sq_le hf)

theorem acs_const [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, f x ≤ g x * c)
    (hf : Pleasant f := by fun_prop) (hg : Pleasant g := by fun_prop) :
    avg μ f ≤ Real.sqrt (avg μ (fun x => g x ^ 2)) * c := by
  simpa only [avg_const, Real.sqrt_sq hc] using acs μ h

end avg

variable {κ : Bool → ℝ} {A : Arena κ} {m : ℕ}

namespace Shape

variable (w : Shape A m)

def S := avg (gauss _) (fun z => ‖w.c z‖ ^ 2)
def Q4 := avg (gauss _) (fun z => ‖w.c z‖ ^ 4)
def M (j : ℕ) := avg (gauss _) (fun z => A.moment j (w.c z))
def E := avg (gauss _) (fun z => A.env (w.L z))

theorem S_nn : 0 ≤ w.S := ann2 _ (by fun_prop)

theorem S_sq : w.S ^ 2 ≤ w.Q4 := by
  simpa only [S, Q4, ← pow_mul] using avg_sq_le (μ := gauss _)
    (show Pleasant (fun z => ‖w.c z‖^2) by fun_prop)

theorem Q4_nn : 0 ≤ w.Q4 := (sq_nonneg _).trans w.S_sq

theorem M_nn [A.Valid] (j) : 0 ≤ w.M j := ann _ fun _ => moment_nonneg ..

theorem E_nn [A.Valid] : 0 ≤ w.E := ann _ fun _ => env_nonneg ..

end Shape

namespace Plan

variable (p : Plan A m)

def D := avg (gauss _) (fun z => ‖p.R.proj (p.pc z)‖ ^ 2)
def B := avg (gauss _) (fun z => ‖p.c z‖ ^ 2 + p.pc z ⬝ A.p p.h (-p.c z))
def GG (i : Bool) := avg (gauss _) (fun z => ‖p.G i z‖ ^ 2)
def gg (i : Bool) := avg (gauss _) (fun z => ‖p.g i z‖ ^ 2)
def slope := ‖A.G p.h p.K‖

theorem slope_nn : 0 ≤ p.slope := nn _

theorem gg_nn (i) : 0 ≤ p.gg i := ann2 _ (by fun_prop)

variable [A.Valid]

theorem GG_nn (i) : 0 ≤ p.GG i := ann2 _ (by fun_prop)

theorem gg_le (i) : p.gg i ≤ p.GG i :=
  amono _ fun _ => pow_le_pow_left₀ (norm_nonneg _) (p.norm_g ..) _

theorem D_nn : 0 ≤ p.D := ann2 _ (by fun_prop)

theorem avg_off : avg (gauss _) (fun z => p.R.off (p.pc z)^2) = p.S - p.D := by
  simp only [off_sq, norm_pc, avg_sub, Shape.S, D]

theorem D_le : p.D ≤ p.S :=
  sub_nonneg.mp (p.avg_off ▸ ann2 _ (by fun_prop))

theorem B_bounds : 0 ≤ p.B ∧ p.B ≤ 2 * p.S := by
  have h := abs_amono (gauss _) fun z => abs_cs (p.pc z) (A.p p.h (-p.c z))
  simp only [norm_pc, norm_p, norm_neg, ← sq, abs_le] at h
  rw [B, avg_add, Shape.S]
  exact ⟨by linarith, by linarith⟩

theorem B_nn : 0 ≤ p.B := p.B_bounds.1

theorem B_le : p.B ≤ 2 * p.S := p.B_bounds.2

theorem B_mono {h} (t : A.Move p.h h) : p.B ≤ (p.grade h).B := by
  unfold B
  refine amono _ fun z => add_le_add le_rfl ?_
  simpa only [pc, t.tr_p, grade] using t.dot_tr (p.pc z) (A.p p.h (-p.c z))

theorem D_mono {h} (t : A.Move p.h h) : p.D ≤ (p.grade h).D := by
  unfold D
  refine amono _ fun z => ?_
  have h0 := (sq_nonneg _).trans_eq (t.proj_dist (p.pc z))
  simpa only [pc, t.tr_p, grade] using sub_nonneg.mp h0

/-- Sharp Gaussian estimate weaker form. -/
theorem sharp (i) : κ i / 2 * p.GG i + A.e (p.T i) (p.T i) ≤
    (1 + κ i / 2) * (Real.sqrt (p.GG i) * ‖A.G p.h (p.T i)‖) := by
  calc
    _ ≤ (1 + κ i / 2) * avg (gauss _) (fun z => A.G p.h (p.T i) ⬝ p.G i z) :=
      Arena.Valid.sharp p.h i p.L
    _ ≤ _ := by
      have := k_pos (A := A) i
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold GG
      refine acs_const _ (nn _) fun z => ?_
      rw [Room.symm]
      exact cs ..

/-- Squared calibration error. -/
def calibration (i : Bool) := avg (gauss _) (fun z => dist (p.G i z) (p.pc z)^2)

theorem cal_nn (i) : 0 ≤ p.calibration i := ann2 _ (by fun_prop)

theorem cal_le (i) : p.calibration i ≤ p.GG i - p.S := by
  rw [GG, Shape.S, ← avg_sub, calibration]
  refine amono _ fun z => ?_
  rw [sqdist, norm_pc]
  have h := p.dot_pc i z z
  rw [real_inner_self_eq_norm_sq] at h
  linarith

end Plan

theorem sq_sub_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) {d : ℝ} (h : dist x y ≤ d) :
    ‖x‖^2 - ‖y‖^2 ≤ 2 * (‖x‖ * d) := by
  have ht : ‖x‖ - ‖y‖ ≤ d := (norm_sub_norm_le x y).trans (by rwa [← dist_eq_norm])
  nlinarith [sq_nonneg (‖x‖-‖y‖), mul_le_mul_of_nonneg_left ht (norm_nonneg x)]

namespace Plan

variable (p : Plan A m) [A.Valid]

theorem dist_g_proj (i z) :
    dist (p.g i z) (p.R.proj (p.pc z)) ≤ dist (p.G i z) (p.pc z) := by
  rw [← p.proj_G]
  exact dist_proj ..

theorem gg_sub (i) : (p.gg i - p.D) / 2 ≤
    Real.sqrt (p.gg i) * Real.sqrt (p.calibration i) := by
  rw [gg, D, ← avg_sub, ← avg_div, calibration]
  refine acs _ fun z => ?_
  rw [div_le_iff₀ (by norm_num), mul_comm _ (2:ℝ)]
  exact sq_sub_le _ _ (p.dist_g_proj i z)

theorem D_sub (i) : (p.D - p.gg i) / 2 ≤
    Real.sqrt p.D * Real.sqrt (p.calibration i) := by
  rw [gg, D, ← avg_sub, ← avg_div, calibration]
  refine acs _ fun z => ?_
  rw [div_le_iff₀ (by norm_num), mul_comm _ (2:ℝ)]
  exact sq_sub_le _ _ (by rw [dist_comm]; exact p.dist_g_proj i z)

end Plan

/-! ## Bonus and Euler values on covariance tests -/

theorem Shape.pair_avg (w : Shape A m) (b : A.T →ₗ[ℝ] A.T →ₗ[ℝ] ℝ) (i j) :
    avg (gauss (Param m × Param m)) (fun z => b (w.test i z.1) (w.test j z.2)) =
      b (w.T i) (w.T j) := by
  rw [gauss_fubini (by fun_prop)]
  simp only [avg_pull, T]

theorem Plan.b_T (p : Plan A m) [A.Valid] (i j) :
    A.b p.h (p.T i) (p.T j) = A.e (p.T i) (p.T j) +
      kij κ i j * ((p.gg i - ‖A.g p.h (p.T i)‖^2)/2) := by
  rw [← p.pair_avg]
  simp only [p.b_test, avg_add, avg_const_mul, p.pair_avg, avg_associated_sq, p.avg_g, gg]

def Arena.Sound (A : Arena κ) : Prop :=
  ∀ i j z u, |A.err i j z u| ≤ A.env (z.1, u.2) + A.env (u.1, z.2)

namespace Shape

variable (w : Shape A m)

theorem sound (h : A.Sound) (i j z z') :
    |w.err i j z z'| ≤ A.env (w.L (z.1, z'.2)) + A.env (w.L (z'.1,z.2)) := h ..

theorem avg_err (i j) :
    avg (gauss (Param m × Param m)) (fun z => w.err i j z.1 z.2) =
      A.e (w.T i) (w.T j) + kij κ i j * (w.S / 2) := by
  have hc : avg (gauss (Param m × Param m)) (fun z => ⟪w.c z.1, w.c z.2⟫) = 0 := by
    rw [gauss_fubini (by fun_prop)]
    simp only [avg_const_inner, w.avg_c, inner_zero_right, avg_zero]
  simp only [err_formula, avg_sub, pair_avg, hc, avg_const_mul, avg_associated_sq,
    avg_c, _root_.norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_sub, sub_neg_eq_add, S]

variable [A.Valid]

open MeasureTheory

theorem e_T (h : A.Sound) (i j) :
    |A.e (w.T i) (w.T j) + kij κ i j * (w.S / 2)| ≤ w.E + w.E := by
  let μ := gauss (Param m)
  let ν := gauss (Param m × Param m)
  have fst : MeasurePreserving Prod.fst μ (gauss (Half m)) :=
    measurePreserving_fst (ν := gauss (Half m))
  have snd : MeasurePreserving Prod.snd μ (gauss (Half m)) :=
    measurePreserving_snd (μ := gauss (Half m))
  have h1 : MeasurePreserving (fun z => (z.1.1,z.2.2)) ν μ := fst.prod snd
  have h2 : MeasurePreserving (fun z => (z.2.1,z.1.2)) ν μ :=
    h1.comp (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  rw [← avg_err]
  refine (abs_amono (gauss (Param m × Param m)) fun z => w.sound h i j z.1 z.2).trans_eq ?_
  rw [avg_add]
  exact congrArg₂ _ (avg_comp h1 (fun z => A.env (w.L z)) (by fun_prop))
    (avg_comp h2 (fun z => A.env (w.L z)) (by fun_prop))

end Shape

theorem Shape.K_eq (w : Shape A m) (i : Bool) : w.K = w.T i + w.T (!i) := by
  cases i
  · rfl
  · exact add_comm ..

@[simp] theorem kij_not (i) : kij κ i (!i) = 0 := by cases i <;> rfl

@[simp] theorem kij_self (i) : kij κ i i = κ i := by simp [kij]

theorem Plan.T_bound (p : Plan A m) [A.Valid] (i : Bool) :
    ‖A.G p.h (p.T i)‖ ^ 2 + A.e (p.T i) (p.T (!i)) ≤ p.slope * ‖A.G p.h (p.T i)‖ := by
  have hb := bonus p.h (p.good_T i) (p.good_T (!i))
  rw [p.b_T, kij_not, zero_mul, add_zero] at hb
  refine le_trans ?_ (A.d_slope p.h p.good_K (A.G p.h (p.T i)))
  rw [p.K_eq i, map_add, A.d_G p.h (p.good_T i)]
  exact add_le_add le_rfl hb

/-! ## Mean pairing against a comparison flag -/

namespace Plan

variable (p : Plan A m)

def mean (v : A.U) :=
  avg (gauss _) (fun z => p.pc z ⬝ A.p p.h v)

def width := sSup (p.mean '' {v | ‖v‖ ≤ 1})

variable [A.Valid]

theorem mean_nn (v : A.U) : 0 ≤ p.mean v := by
  simpa only [avg_inner_const, p.avg_c, inner_zero_left, mean, pc] using
    amono (gauss _) (fun z => A.dot_p p.h (p.c z) v)

theorem mean_scale {t : ℝ} (ht : 0 ≤ t) (v) :
    p.mean (t • v) = t * p.mean v := by
  simp only [mean, A.p_scale _ ht, scaleR ht, avg_const_mul]

theorem mean_mono {h} (t : A.Move p.h h) (v : A.U) : p.mean v ≤ (p.grade h).mean v := by
  unfold mean
  refine amono _ fun z => ?_
  simpa only [pc, t.tr_p, grade] using t.dot_tr (p.pc z) (A.p p.h v)

theorem mean_le (v : A.U) : p.mean v ≤ Real.sqrt p.S * ‖v‖ := by
  unfold mean Shape.S
  refine acs_const _ (norm_nonneg _) fun z => ?_
  simpa only [norm_pc, norm_p] using cs (p.pc z) (A.p p.h v)

theorem le_width {v : A.U} (hv : ‖v‖ ≤ 1) : p.mean v ≤ p.width := by
  refine le_csSup ?_ ⟨v,hv,rfl⟩
  use Real.sqrt p.S
  rintro _ ⟨w,hw,rfl⟩
  exact (p.mean_le w).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hw)

theorem width_nn : 0 ≤ p.width :=
  (p.mean_nn 0).trans (p.le_width (by simp))

theorem mean_width (v : A.U) : p.mean v ≤ p.width * ‖v‖ := by
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · simpa only [← hv, mul_zero] using p.mean_le v
  · have h : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv.ne']
    have r := p.le_width h
    rwa [mean_scale p (by positivity), inv_mul_le_iff₀ hv, mul_comm] at r

omit [A.Valid] in
theorem near_width {ε : ℝ} (h : 0 < ε) :
    ∃ v : A.U, ‖v‖ ≤ 1 ∧ p.width - ε < p.mean v := by
  unfold width
  obtain ⟨_,⟨v,hv,rfl⟩,hw⟩ := exists_lt_of_lt_csSup
    (show (p.mean '' {v | ‖v‖ ≤ 1}).Nonempty from ⟨_,0,by simp,rfl⟩)
    (sub_lt_self _ h)
  exact ⟨v,hv,hw⟩

theorem mean_core (i : Bool) (v : A.U) :
    p.mean v ≤ Real.sqrt (p.calibration i) * ‖v‖ +
      (Real.sqrt (p.GG i) * p.R.off (A.p p.h v) +
        ‖A.g p.h (p.T i)‖ * ‖v‖) := by
  let f := A.p p.h v
  let h := p.R.proj f
  have hf : ‖f‖ = ‖v‖ := norm_p ..
  let m := avg (gauss _) (fun z => p.G i z ⬝ f)
  have h1 : p.mean v - m ≤ Real.sqrt (p.calibration i) * ‖v‖ := by
    unfold mean m calibration
    rw [← avg_sub]
    refine acs_const _ (norm_nonneg _) fun z => ?_
    rw [← hf, dist_comm]
    exact Room.diff ..
  have h2 : m - ⟪A.g p.h (p.T i), h⟫ ≤ Real.sqrt (p.GG i) * p.R.off f := by
    unfold m GG
    rw [← p.avg_g, ← avg_inner_const, ← avg_sub]
    refine acs_const _ (off_nn _) fun z => ?_
    rw [← p.proj_G, ← embedR]
    exact diffR ..
  have h3 : ⟪A.g p.h (p.T i), h⟫ ≤ ‖A.g p.h (p.T i)‖ * ‖v‖ :=
    (real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left ((norm_proj f).trans_eq hf) (norm_nonneg _))
  exact (sub_le_iff_le_add.mp h1).trans
    (add_le_add le_rfl ((sub_le_iff_le_add.mp h2).trans (add_le_add le_rfl h3)))

end Plan

end OAI.NumberTheory.BSD.RADCOM.Frames
