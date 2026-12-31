module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Endpoint asymptotics (PRS Poisson kernel)

For the kernel from the preceding file, at points with fixed time-plus-radius,
asymptotics in two regimes:
* approach the null boundary at fixed frequency;
* high frequency at fixed interior point.

We prove just enough Haar integration formulas to reduce everything to
elementary 1D calculus in an affine height coordinate.

The radial parameter here is `x`, twice the radius on that slice; not
PRS x. We need the null endpoint (x = 1) and `crest` (x = 1/2).
The second half of the file expresses Poisson fields in terms of
these radial profiles; we end with a conversion from the null-frame
notation into EF.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Filter Matrix MeasureTheory Set Sphere
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tempo Aligned SOBo
sb_fix_matrix

open Sphere.SO (ang)

def height (g : SO) := (1 + ang g 2) / 2

theorem height_one : height 1 = 1 := by rw [height, SO.ang_one, Pi.single_eq_same]; norm_num

theorem height_ct : Continuous height :=
  (continuous_const.add ((continuous_apply _).comp SO.continuous_ang)).div_const _

theorem height_mem (g : SO) : height g ∈ Icc 0 1 := by
  have h := SO.dot_ang g
  rw [dotProduct, Fin.sum_univ_three] at h
  rw [height]
  constructor <;> nlinarith

namespace Moments

def slope (i : Tang) (g : SO) := cart g i 2 / 2

theorem slope_sq (g : SO) : ∑ i, slope i g ^ 2 = height g * (1 - height g) := by
  have h := congrArg (fun M => M 2 2) (SO.mul_transpose g)
  simp only [mul_apply, transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at h
  rw [Fin.sum_univ_two]
  change (g.1 2 0 / 2) ^ 2 + (g.1 2 1 / 2) ^ 2 =
    ((1 + g.1 2 2) / 2) * (1 - (1 + g.1 2 2) / 2)
  linear_combination h / 4

theorem slope_ct (i : Tang) : Continuous (slope i) :=
  (rotCoord_continuous (2, i.castSucc)).div_const _

def d (n : ℕ) (i : Tang) (g : SO) : ℝ :=
  n * height g ^ (n-1) * slope i g ^ 2 + height g ^ n * (1/2 - height g)

theorem d_ct (n i) : Continuous (d n i) :=
  ((continuous_const.mul (height_ct.pow _)).mul ((slope_ct i).pow _)).add
    ((height_ct.pow _).mul (continuous_const.sub height_ct))

theorem d_int (n i) : ∫ g, d n i g ∂σ = 0 := by
  refine integral_total i ((height_ct.pow n).mul (slope_ct i)) (d_ct n i) (fun g => ?_)
  have dh : HasDerivAt (fun t => height (g * swing i t)) (slope i g) 0 :=
    ((hasDerivAt_pi.mp (deriv_ang g i) 2).const_add _).div_const _
  have ds : HasDerivAt (fun t => slope i (g * swing i t)) (1/2 - height g) 0 := by
    convert! (hasDerivAt_pi.mp (deriv_cart g i i) 2).div_const 2 using 1
    rw [height, ite_eq_left rfl, Pi.neg_apply]; ring
  convert! (dh.pow n).mul ds using 1
  rw [d, Pi.pow_apply, swing_zero, mul_one]
  ring

theorem d_sum (n : ℕ) (g) :
    (n + 1 : ℝ) * height g ^ (n : ℕ) - (n + 2 : ℝ) * height g ^ ((n : ℕ)+1) =
      ∑ i, d n i g := by
  simp only [d, Finset.sum_add_distrib, ← Finset.mul_sum, slope_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  cases n with
  | zero => push_cast; ring
  | succ n => rw [Nat.succ_sub_one]; ring

theorem moments (n : ℕ) : (n+1 : ℝ) * ∫ g, height g ^ n ∂σ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e (c : ℝ) (n : ℕ) : Integrable (fun g => c * height g ^ n) σ := integrable_cont (μ := σ)
      ((continuous_const (y := c)).mul (height_ct.pow n))
    symm
    rw [show (↑(n+1 : ℕ)+1 : ℝ) = n + 2 from by push_cast; ring, ← ih, ← sub_eq_zero,
      ← integral_const_mul, ← integral_const_mul, ← integral_sub (e ..) (e ..)]
    simp_rw [d_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_cont (d_ct n i))]
    exact Finset.sum_eq_zero fun i _ => d_int n i

theorem poly (p : Polynomial ℝ) :
    ∫ g, p.eval (height g) ∂σ = ∫ u in (0:ℝ)..1, p.eval u := by
  have a (p : Polynomial ℝ) : Integrable (fun g => p.eval (height g)) σ :=
    integrable_cont (μ := σ) ((Polynomial.continuous p).comp height_ct)
  have b (p : Polynomial ℝ) := p.continuous.intervalIntegrable (μ := volume) 0 1
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    rw [integral_add (a p) (a q), hp, hq, intervalIntegral.integral_add (b p) (b q)]
  | monomial n c =>
    simp_rw [Polynomial.eval_monomial]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    congr 1
    exact (eq_div_iff_mul_eq (by positivity)).mpr ((mul_comm ..).trans (moments n))

end Moments

theorem on_height {E : Type} [TopologicalSpace E] {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) :
    Continuous (fun g => f (height g)) :=
  hf.comp_continuous height_ct height_mem

theorem unit_int {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

theorem uniform_real {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∫ g, f (height g) ∂σ = ∫ u in (0:ℝ)..1, f u := by
  rw [← dist_le_zero]
  refine le_of_forall_gt_imp_ge_of_dense (fun ε h => ?_)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf _ (half_pos h)
  refine (dist_triangle _ (∫ g, p.eval (height g) ∂σ) _).trans ?_
  refine (add_le_add (b := ε/2) (d := ε/2) ?_ ?_).trans_eq (add_halves _)
  · rw [dist_comm, dist_eq_norm, ← integral_sub (integrable_cont
      (on_height p.continuous.continuousOn)) (integrable_cont (on_height hf))]
    simpa using norm_integral_le_of_norm_le_const (μ := σ)
      (f := fun g => p.eval (height g) - f (height g))
      (.of_forall fun g => (hp _ (height_mem g)).le)
  · rw [Moments.poly, dist_eq_norm,
      ← intervalIntegral.integral_sub (p.continuous.intervalIntegrable ..) (unit_int hf)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_).trans_eq (by simp)
    rw [uIoc_of_le zero_le_one]
    exact fun x hx => (hp x (Ioc_subset_Icc_self hx)).le

theorem uniform {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    ∫ g, f (height g) ∂σ = ∫ u in (0:ℝ)..1, f u := by
  have e (L : ℂ →L[ℝ] ℝ) : L (∫ g, f (height g) ∂σ) = L (∫ u in (0:ℝ)..1, f u) := by
    rw [← L.integral_comp_comm (integrable_cont (on_height hf)),
      ← L.intervalIntegral_comp_comm (unit_int hf)]
    exact uniform_real (L.continuous.comp_continuousOn hf)
  exact Complex.ext (e Complex.reCLM) (e Complex.imCLM)

/-! ## Averaging at fixed height -/

def axis : Subgroup SO where
  carrier := {g | ang g = ang 1}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change ang _ = _
    rw [SO.ang_mul, show ang b = _ from hb, ← SO.ang_mul, mul_one]
    exact ha
  inv_mem' := by
    intro a ha
    change ang _ = _
    calc
      _ = ang (a⁻¹ * 1) := by rw [mul_one]
      _ = _ := by
        rw [SO.ang_mul]
        nth_rw 1 [← (show ang a = _ from ha)]
        rw [← SO.ang_mul, inv_mul_cancel]

instance : CompactSpace axis :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq SO.continuous_ang continuous_const).isCompact

theorem axis_ang (k : axis) : ang k.val = ang 1 := k.property

theorem axis_right (g : SO) (k : axis) : ang (g * k.val) = ang g := by
  rw [SO.ang_mul, axis_ang, ← SO.ang_mul, mul_one]

theorem axis_left (k : axis) (g : SO) : height (k.val * g) = height g := by
  have e : ang k.val ⬝ᵥ ang (k.val * g) = ang 1 ⬝ᵥ ang g := by
    simpa only [← SO.ang_mul, mul_one] using SO.dot k.val (ang 1) (ang g)
  simp only [axis_ang, SO.ang_one, single_dotProduct, one_mul] at e
  rw [height, e, height]

namespace Latitude

abbrev G := axis × axis

abbrev μ : Measure G := probability G

def move (r : G) (g : SO) : SO := r.1.val * g * (r.2⁻¹).val

theorem move_mul (r s : G) (g : SO) : move (r*s) g = move r (move s g) := by
  simp [move, mul_assoc]

theorem move_height (r : G) (g : SO) : height (move r g) = height g := by
  rw [← axis_left r.1 g]
  simp only [height, move, axis_right]

theorem move_ct : Continuous (fun p : G × SO => move p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst.fst).mul continuous_snd).mul
    (continuous_subtype_val.comp continuous_fst.snd.inv)

theorem move_left_ct (g : SO) : Continuous (fun r => move r g) :=
  ((continuous_subtype_val.comp continuous_fst).mul (continuous_const (y := g))).mul
    (continuous_subtype_val.comp continuous_snd.inv)

def avg (f : SO → ℂ) (g : SO) := ∫ r, f (move r g) ∂μ

theorem avg_move (f) (r) (g) : avg f (move r g) = avg f g := by
  simp only [avg, ← move_mul]
  exact integral_mul_right_eq_self (fun s => f (move s g)) r

variable {f : SO → ℂ} {m : ℕ}

theorem avg_poly (hf : APoly m f) : APoly m (avg f) :=
  IsPoly.integral (.of_forall fun _ => (hf.rot_right _).rot_left _)
    (fun g => integrable_cont ((hf.continuous rotCoord_continuous).comp
      (move_left_ct g)))

theorem int_move (r : G) (f : SO → ℂ) :
    ∫ g, f (move r g) ∂σ = ∫ g, f g ∂σ :=
  (integral_mul_left_eq_self (fun g => f (g * _)) _).trans (integral_mul_right_eq_self _ _)

theorem int_avg (hf : Continuous f) : ∫ g, avg f g ∂σ = ∫ g, f g ∂σ := by
  have hi : Integrable (Function.uncurry (fun r g => f (move r g))) (μ.prod σ) :=
    integrable_cont (hf.comp move_ct)
  unfold avg
  rw [← integral_integral_swap hi]
  simp [int_move]

theorem int_height (hf : Continuous f) {k : ℝ → ℂ} (hk : ContinuousOn k (Icc 0 1)) :
    ∫ g, k (height g) * f g ∂σ = ∫ g, k (height g) * avg f g ∂σ := by
  have e : Continuous (fun g => k (height g) * f g) := (on_height hk).mul hf
  rw [← int_avg e]
  simp only [avg, move_height, integral_const_mul]

private theorem polar {x y r : ℝ} (h : x^2 + y^2 = r^2) :
    ∃ t, Real.cos t * r = x ∧ Real.sin t * r = y := by
  by_cases hr : r = 0
  · subst r
    exact ⟨0, by nlinarith, by nlinarith⟩
  let z : ℂ := ⟨x/r, y/r⟩
  have hz : ‖z‖ = 1 := by
    have : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      field_simp; exact h
    nlinarith only [this, norm_nonneg z]
  have ne : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  exact ⟨z.arg, by rw [Complex.cos_arg ne, hz, div_one]; exact div_mul_cancel₀ _ hr,
    by rw [Complex.sin_arg, hz, div_one]; exact div_mul_cancel₀ _ hr⟩

theorem azimuth {g : SO} {t : ℝ} (e : Real.cos t = ang g 2) :
    ∃ k : axis, ang (k.val * SO.arc t) = ang g := by
  have h := SO.dot_ang g
  rw [dotProduct, Fin.sum_univ_three, ← e] at h
  obtain ⟨s, x, y⟩ := polar (x := ang g 0) (y := ang g 1) (r := Real.sin t)
    (by linarith only [h, Real.sin_sq_add_cos_sq t])
  have a : ang (SO.phase s) = ang 1 := by simpa only [one_mul] using SO.phase_ang 1 s
  refine ⟨⟨SO.phase s, a⟩, funext fun i => ?_⟩
  change (SO.phaseM s * SO.arcM t) i 2 = _
  rw [mul_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [SO.phaseM, SO.arcM, x, y, e]

theorem avg_arc {g : SO} {t : ℝ} (e : Real.cos t = ang g 2) :
    avg f g = avg f (SO.arc t) := by
  obtain ⟨k, hk⟩ := azimuth e
  let a := k.val * SO.arc t
  have p : ang (g⁻¹ * a) = ang 1 := by
    rw [SO.ang_mul, show ang a = ang g from hk, ← SO.ang_mul, inv_mul_cancel]
  let l : axis := ⟨_, p⟩
  have eqn : move (k,l) (SO.arc t) = g := by
    change a * (g⁻¹ * a)⁻¹ = g
    group
  rw [← eqn, avg_move]

/-! An angular polynomial along a meridian has a smooth even part as
function of cosine. -/

private def Form (f : ℝ → ℝ) :=
  ∃ a b : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
    ∀ t, f t = a (Real.cos t) + Real.sin t * b (Real.cos t)

private theorem form_const (c : ℝ) : Form (fun _ => c) :=
  ⟨_, _, contDiff_const (c := c), contDiff_const (c := 0), by simp⟩

private theorem form_mul {f g} (hf : Form f) (hg : Form g) : Form (fun t => f t * g t) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  refine ⟨fun x => a x * c x + (1-x^2) * b x * d x, fun x => a x * d x + b x * c x,
    by fun_prop, by fun_prop, fun t => ?_⟩
  beta_reduce
  rw [h,k]
  linear_combination b (Real.cos t) * d (Real.cos t) * Real.sin_sq_add_cos_sq t

private theorem form_arc (i j) : Form (fun t => (SO.arc t).val i j) := by
  have c : Form Real.cos := ⟨id, fun _ => 0, contDiff_id, contDiff_const, by simp⟩
  have s : Form Real.sin := ⟨fun _ => 0, fun _ => 1, contDiff_const, contDiff_const, by simp⟩
  have n : Form (fun t => -Real.sin t) :=
    ⟨fun _ => 0, fun _ => -1, contDiff_const, contDiff_const, by simp⟩
  fin_cases i <;> fin_cases j
  · exact c
  · exact form_const 0
  · exact s
  · exact form_const 0
  · exact form_const 1
  · exact form_const 0
  · exact n
  · exact form_const 0
  · exact c

private theorem monom_even (m : ℕ) (k) :
    ∃ a, ContDiff ℝ ∞ a ∧ ∀ t,
      monom rotCoord m (SO.arc t) k + monom rotCoord m (SO.arc (-t)) k =
        a (Real.cos t) + a (Real.cos t) := by
  have forms (s : Finset (Fin m)) :
      Form (fun t => ∏ j ∈ s, (k j).elim 1 (rotCoord (SO.arc t))) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact form_const _
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      refine form_mul ?_ ih
      cases k j with
      | none => exact form_const 1
      | some p => exact form_arc p.1 p.2
  obtain ⟨a,b,ha,_,h⟩ := forms Finset.univ
  exact ⟨a, ha, fun t => by
    beta_reduce at h
    rw [monom, monom, h, h, Real.cos_neg, Real.sin_neg]; ring⟩

theorem profile (hf : APoly m f) :
    ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ ∀ g, avg f g = h (height g) := by
  obtain ⟨c,hc⟩ := (avg_poly hf).expansion
  choose a ha e using monom_even m
  refine ⟨fun x => ∑ k, a k (2*x - 1) • c k, by fun_prop, fun g => ?_⟩
  have h := height_mem g
  rw [height, mem_Icc] at h
  let t := Real.arccos (ang g 2)
  have ct : Real.cos t = ang g 2 := Real.cos_arccos (by linarith) (by linarith)
  beta_reduce
  rw [show 2 * height g - 1 = Real.cos t from by rw [height, ct]; ring]
  have e1 := (avg_arc ct).trans (hc _)
  have e2 := (avg_arc ((Real.cos_neg t).trans ct)).trans (hc _)
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [two_mul, two_mul]
  refine (congrArg₂ (·+·) e1 e2).trans ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [← add_smul, e, add_smul]

theorem reduce (hf : Continuous f) {h : ℝ → ℂ} (hh : Continuous h)
    (e : ∀ g, avg f g = h (height g))
    {k : ℝ → ℂ} (hk : ContinuousOn k (Icc 0 1)) :
    ∫ g, k (height g) * f g ∂σ = ∫ u in (0:ℝ)..1, k u * h u := by
  rw [int_height hf hk]
  simp only [e]
  exact uniform (hk.mul hh.continuousOn)

end Latitude

theorem height_south : height SO.south = 0 := by simp [height, SO.ang_south, SO.ang_one]

/-! ## Unit interval calculation -/

theorem phase_le {s : ℂ} (hs : 1 ≤ s.re) {D E : ℝ} (hd : 0 < D) (he : D ≤ E) :
    ‖phase s D E‖ ≤ D / E := by
  rw [phase_eq _ hd (hd.trans_le he), Complex.norm_exp, ← Complex.ofReal_sub,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h := sub_nonpos.mpr (Real.log_le_log hd he)
  calc
    _ ≤ Real.exp (Real.log D - Real.log E) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_right hs h).trans_eq (one_mul _))
    _ = _ := by rw [Real.exp_sub, Real.exp_log hd, Real.exp_log (hd.trans_le he)]

theorem phase_step (s : ℂ) {D E : ℝ} (hd : 0 < D) (he : 0 < E) :
    phase (s+1) D E = phase s D E * (D / (E : ℂ)) := by
  unfold phase
  rw [add_mul, one_mul, Complex.exp_add, Complex.exp_sub (Complex.log _) _,
    Complex.exp_log (cne hd), Complex.exp_log (cne he)]

namespace UnitCalc

def E (x u : ℝ) := 1 - x*u

def K (s : ℂ) (x u : ℝ) := kappa s ((1-x : ℝ) : ℂ) (E x u)

def H (s : ℂ) (x u : ℝ) := phase s ((1-x : ℝ) : ℂ) (E x u)

def value (s : ℂ) (x : ℝ) (a : ℝ → ℂ) := ∫ u in (0:ℝ)..1, K s x u * a u

def rem (s : ℂ) (x : ℝ) (a : ℝ → ℂ) := ∫ u in (0:ℝ)..1, H s x u * a u

variable {x u : ℝ} {s : ℂ} {a : ℝ → ℂ}

theorem pos (hx : x ∈ Ioo 0 1) : 0 < 1-x := sub_pos.mpr hx.2

theorem low (hx : x ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) : 1-x ≤ E x u :=
  sub_le_sub_left ((mul_le_mul_of_nonneg_left hu.2 hx.1.le).trans_eq (mul_one _)) _

theorem E_pos (hx : x ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) : 0 < E x u :=
  (pos hx).trans_le (low hx hu)

theorem H_le (hs : 1 ≤ s.re) (hx : x ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    ‖H s x u‖ ≤ (1-x) / E x u :=
  phase_le hs (pos hx) (low hx hu)

theorem H_le_one (hs : 1 ≤ s.re) (hx : x ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    ‖H s x u‖ ≤ 1 :=
  (H_le hs hx hu).trans ((div_le_one (E_pos hx hu)).mpr (low hx hu))

theorem deriv_H (s : ℂ) (hx : x ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    HasDerivAt (H s x) (x * K s x u) u := by
  have d : HasDerivAt (E x) (-x) u := by
    simpa using! (((hasDerivAt_id' u).const_mul x).const_sub (1:ℝ))
  convert! deriv_phase s (hasDerivAt_const _ _) d (pos hx) (E_pos hx hu) using 1
  rw [K, kappa]
  push_cast
  ring

theorem H_ct (s : ℂ) (hx : x ∈ Ioo 0 1) : ContinuousOn (H s x) (Icc 0 1) :=
  fun _ hu => (deriv_H s hx hu).continuousAt.continuousWithinAt

theorem E_smooth (x : ℝ) : ContDiff ℝ ∞ (fun u => (E x u : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem K_ct (s : ℂ) (hx : x ∈ Ioo 0 1) : ContinuousOn (K s x) (Icc 0 1) :=
  fun _ hu => (kappa_ct continuousAt_const continuousAt_const
    (E_smooth x).continuous.continuousAt (slit (pos hx)) (slit (E_pos hx hu))).continuousWithinAt

theorem deriv_smooth (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (deriv a) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

theorem value_eq (s : ℂ) (hx : x ∈ Ioo 0 1) (ha : ContDiff ℝ ∞ a) :
    value s x a = (a 1 - H s x 0 * a 0 - rem s x (deriv a)) / x := by
  have one : H s x 1 = 1 := by simp [H, E, phase]
  have d : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt (H s x) (x * K s x u) u := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ => deriv_H s hx
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun u => x * K s x u)
    d (fun u _ => (ha.differentiable (by simp) u).hasDerivAt)
    (unit_int (continuousOn_const.mul (K_ct s hx)))
    ((deriv_smooth ha).continuous.intervalIntegrable ..)
  simp only [one, one_mul, mul_assoc, intervalIntegral.integral_const_mul] at e
  rw [value, rem, e, sub_sub_cancel, mul_div_cancel_left₀ _ (cne hx.1)]

theorem rem_bound (hs : 1 ≤ s.re) (hx : x ∈ Ioo 0 1) (ha : Continuous a) :
    ‖rem s x a‖ ≤ ∫ u in (0:ℝ)..1, ‖a u‖ := by
  rw [rem, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine norm_integral_le_of_norm_le (ha.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (H_le_one hs hx (Ioc_subset_Icc_self hu))

theorem value_bound (hx : x ∈ Ioo 0 1) (ha : ContDiff ℝ ∞ a) :
    ∃ C, ∀ s : ℂ, 1 ≤ s.re → ‖value s x a‖ ≤ C := by
  refine ⟨(‖a 1‖ + ‖a 0‖ + ∫ u in (0:ℝ)..1, ‖deriv a u‖) / ‖(x : ℂ)‖, fun s hs => ?_⟩
  rw [value_eq _ hx ha, norm_div]
  refine div_le_div_of_nonneg_right ((norm_sub_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add le_rfl ?_))
    (rem_bound hs hx (deriv_smooth ha).continuous))) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (H_le_one hs hx (left_mem_Icc.mpr zero_le_one))

theorem s_rem (s : ℂ) (hx : x ∈ Ioo 0 1) (a) :
    s * rem s x a = value s x (fun u => E x u * a u) := by
  rw [rem, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  rw [uIcc_of_le zero_le_one] at hu
  rw [K, kappa, ← mul_assoc (_ / _), div_mul_cancel₀ _ (cne (E_pos hx hu)), mul_assoc]
  rfl

theorem high {s : ℕ → ℂ} {w : ℂ} (hs : ∀ n, 1 ≤ (s n).re)
    (hsi : Tendsto (fun n => ‖s n‖) atTop atTop) (hx : x ∈ Ioo 0 1)
    (hw : Tendsto (fun n => H (s n) x 0) atTop (𝓝 w))
    (ha : ContDiff ℝ ∞ a) :
    Tendsto (fun n => value (s n) x a) atTop (𝓝 ((a 1 - w * a 0)/x)) := by
  have r : Tendsto (fun n => rem (s n) x (deriv a)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := value_bound hx ((E_smooth x).mul (deriv_smooth ha))
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_nhds (x := C) |>.div_atTop hsi)
    have hn : 0 < ‖s n‖ := one_pos.trans_le ((hs n).trans (Complex.re_le_norm _))
    rw [le_div_iff₀' hn, ← norm_mul, s_rem _ hx]
    exact hC _ (hs n)
  simp_rw [fun n => value_eq (s n) hx ha]
  simpa only [sub_zero] using! ((((hw.mul_const (a 0)).const_sub (a 1)).sub r).div_const (x : ℂ))

theorem ev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo 0 1 :=
  Ioo_mem_nhdsLT zero_lt_one

theorem id_lim : Tendsto (fun x => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
  tendsto_id'.mpr nhdsWithin_le_nhds

theorem cone_H (hs : 1 ≤ s.re) (hu : u ∈ Icc 0 1) (ne : u ≠ 1) :
    Tendsto (fun x => H s x u) (𝓝[<] 1) (𝓝 0) := by
  have n : 1 - 1*u ≠ 0 := by simpa [sub_eq_zero] using ne.symm
  refine squeeze_zero_norm' (ev.mono fun _ hx => H_le hs hx hu) ?_
  simpa only [sub_self, zero_div] using!
    ((id_lim.const_sub 1).div ((id_lim.mul_const u).const_sub 1) n)

theorem cone_rem (hs : 1 ≤ s.re) (ha : Continuous a) :
    Tendsto (fun x => rem s x a) (𝓝[<] 1) (𝓝 0) := by
  rw [← intervalIntegral.integral_zero (a := (0:ℝ)) (b := 1) (μ := volume)]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u => ‖a u‖)
    ?_ ?_ (ha.norm.intervalIntegrable ..) ?_
  · rw [uIoc_of_le zero_le_one]
    exact ev.mono fun _ hx =>
      (unit_int ((H_ct s hx).mul ha.continuousOn)).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact ev.mono fun _ hx => .of_forall fun u hu =>
      (norm_mul ..).le.trans (mul_le_of_le_one_left (norm_nonneg _)
        (H_le_one hs hx (Ioc_subset_Icc_self hu)))
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [volume.ae_ne 1] with u ne hu
    simpa using! (cone_H hs (Ioc_subset_Icc_self hu) ne).mul_const (a u)

theorem cone (hs : 1 ≤ s.re) (ha : ContDiff ℝ ∞ a) :
    Tendsto (fun x => value s x a) (𝓝[<] 1) (𝓝 (a 1)) := by
  have z := cone_H hs (left_mem_Icc.mpr zero_le_one) zero_ne_one
  have t := (((z.mul_const (a 0)).const_sub (a 1)).sub
    (cone_rem hs (deriv_smooth ha).continuous)).div
      (Complex.continuous_ofReal.continuousAt.tendsto.comp id_lim) (cne zero_lt_one)
  rw [zero_mul, sub_zero, sub_zero, Complex.ofReal_one, div_one] at t
  exact t.congr' (ev.mono fun _ hx => (value_eq s hx ha).symm)

end UnitCalc

/-! ## Return to kernel on rays -/

def ray (x : ℝ) (g : SO) : V 4 := tx (1-x/2) ((x/2) • ang g)

theorem rad_ray (x) (g) : rad (sp (ray x g)) = |x/2| := by
  rw [ray, sp_tx, rad_smul, SO.rad_ang, mul_one]

theorem ray_mem {x} (hx : x ∈ Ioo 0 1) (g) : ray x g ∈ island := by
  change rad _ < 1 - x/2
  rw [rad_ray, abs_of_pos (half_pos hx.1)]
  linarith only [hx.2]

theorem ray_depth (x) (g) : depth (ray x g) = 1-x := by
  rw [depth_eq, rad_ray, sq_abs, ray, tx_zero]; ring

theorem ray_beam (x) (g h) : beam (ray x g) (g*h) = UnitCalc.E x (height h) := by
  have e : ang (g*h) ⬝ᵥ ang g = ang h 2 := by
    have d := SO.dot g (ang h) (ang 1)
    rwa [← SO.ang_mul, ← SO.ang_mul, mul_one, SO.ang_one, dotProduct_single, mul_one] at d
  rw [beam_eq, ray, tx_zero, sp_tx, dotProduct_smul, e, UnitCalc.E, height, smul_eq_mul]
  ring

theorem ray_smooth (g) : ContDiff ℝ ∞ (fun x => ray x g) := by
  unfold ray
  apply contDiff_pi.mpr
  intro a
  cases a using Fin.cases with
  | zero => simp only [tx_zero]; fun_prop
  | succ i => simp only [tx_succ, Pi.smul_apply]; fun_prop

theorem kernel_ray (s) {x} (hx : x ∈ Ioo 0 1) (g h) :
    kernel s (ray x g) (g*h) = UnitCalc.K s x (height h) := by
  rw [kernel_apply _ (ray_mem hx g), ray_depth, ray_beam]
  rfl

def crest : ℝ := 1 / 2

theorem crest_mem : crest ∈ Ioo 0 1 := by unfold crest; constructor <;> norm_num

def wake (s : ℂ) := UnitCalc.H s crest 0

theorem wake_le {s : ℂ} (hs : 1 ≤ s.re) : ‖wake s‖ ≤ 1 :=
  UnitCalc.H_le_one hs crest_mem (left_mem_Icc.mpr zero_le_one)

theorem wake_step (s) : wake (s+1) = wake s / 2 := by
  unfold wake UnitCalc.H
  rw [phase_step _ (UnitCalc.pos crest_mem) (by simp [UnitCalc.E])]
  simp only [crest, UnitCalc.E]
  push_cast
  ring

open UnitCalc in
theorem K_crest (s : ℂ) {u} (hu : u ∈ Icc 0 1) :
    HasDerivAt (fun x => K s x u)
      ((-4*s-2) * K s crest u + (4*s) * K (s+1) crest u) crest := by
  have d : HasDerivAt (fun x => E x u) (-u) crest := by
    simpa using! (((hasDerivAt_id' crest).mul_const u).const_sub (1:ℝ))
  have he := E_pos crest_mem hu
  have hd := pos crest_mem
  unfold K
  convert! deriv_kappa s ((hasDerivAt_id' crest).const_sub (1:ℝ)) d hd he using 1
  unfold kappa
  rw [phase_step s hd he]
  have eu : (u : ℂ) = 2 - 2 * E crest u := by unfold E crest; push_cast; ring
  rw [Complex.ofReal_neg u, eu, show ((1-crest : ℝ) : ℂ) = 1/2 from by unfold crest; norm_num]
  push_cast
  field_simp [cne he]
  ring

theorem kernel_crest (s : ℂ) (g) :
    HasDerivAt (fun x => kernel s (ray x g))
      ((-4*s-2) • kernel s (ray crest g) + (4*s) • kernel (s+1) (ray crest g)) crest := by
  have d := (((kernel_smooth s (ray_mem crest_mem g)).comp (f := fun x => ray x g)
      crest (ray_smooth g).contDiffAt
    ).differentiableAt (by simp)).hasDerivAt
  convert! d using 1
  apply ContinuousMap.ext
  intro k
  obtain ⟨h, rfl⟩ : ∃ h, k = g*h := ⟨g⁻¹*k, by group⟩
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, kernel_ray _ crest_mem]
  symm
  refine ((ev (g*h)).hasFDerivAt.comp_hasDerivAt crest d).unique
    ((K_crest s (height_mem h)).congr_of_eventuallyEq ?_)
  exact (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds crest_mem)).mono fun _ hx =>
    kernel_ray s hx g h

theorem poisson_crest {m : ℕ} (s : ℂ) (B : Cloth m) (g) :
    HasDerivAt (fun x => poisson s B (ray x g))
      ((-4*s-2) • poisson s B (ray crest g) + (4*s) • poisson (s+1) B (ray crest g)) crest := by
  convert! ((shower B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt crest
    (kernel_crest s g) using 1
  rw [ContinuousLinearMap.coe_restrictScalars', map_add, map_smul, map_smul]
  rfl

open Latitude UnitCalc

variable {m : ℕ}

/-- Mean of the amplitude over frames with given north. Also used for south. -/
def cap (g h : SO) (B : Cloth m) : M4 := ∫ r, dress (g * move r h) B ∂μ

theorem cap_zero (g h : SO) : cap (m := m) g h 0 = 0 := by simp [cap]

theorem cap_int (g h : SO) (B : Cloth m) :
    Integrable (fun r => dress (g * move r h) B) μ :=
  integrable_cont ((continuous_dress B).comp (continuous_const.mul
    (move_left_ct h)))

theorem cap_tangent (g : SO) (k : Kit m) :
    (slots (pullC (P g) (cap g 1 (knit k)))).2 = tangent g k.1 := by
  let L := (ContinuousLinearMap.snd ..).comp (slotsL.comp (pullC (P g)))
  have t (r : G) : L (dress (g * move r 1) (knit k)) = tangent g k.1 := by
    have e : ang (g * move r 1) = ang g := by
      rw [move, mul_one, ← mul_assoc, axis_right, axis_right]
    exact dress_tangent k e
  change L (cap g 1 (knit k)) = _
  rw [cap, ← L.integral_comp_comm (cap_int ..)]
  simp [t]

private theorem ray_reduce (B : Cloth m) (g : SO) (L : M4 →L[ℂ] ℂ) :
    ∃ a, ContDiff ℝ ∞ a ∧
      (∀ h, L (cap g h B) = a (height h)) ∧
      ∀ s x, x ∈ Ioo 0 1 → L (poisson s B (ray x g)) = value s x a := by
  let f h := L (dress (g*h) B)
  have poly : APoly (1+m+1) f :=
    ((poly_dress B).rot_left g).map (L.restrictScalars ℝ).toLinearMap
  obtain ⟨a, ha, eqn⟩ := profile poly
  refine ⟨a, ha, fun h => (L.integral_comp_comm (cap_int g h B)).symm.trans (eqn h), ?_⟩
  intro s x hx
  let F h := kernel s (ray x g) h • dress h B
  have hi : Integrable F σ :=
    integrable_cont ((kernel s (ray x g)).continuous.smul (continuous_dress B))
  rw [poisson, shower_int, ← L.integral_comp_comm hi,
    ← integral_mul_left_eq_self (fun h => L (F h)) g]
  simp only [F, map_smul, kernel_ray _ hx]
  exact reduce (poly.continuous rotCoord_continuous) ha.continuous eqn (K_ct s hx)

theorem mat_lim {α : Type} {l : Filter α} {F : α → M4} {X : M4}
    (h : ∀ L : M4 →L[ℂ] ℂ, Tendsto (fun t => L (F t)) l (𝓝 (L X))) :
    Tendsto F l (𝓝 X) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h (elt i j)

theorem poisson_cone (B : Cloth m) (g : SO) {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun x => poisson s B (ray x g)) (𝓝[<] 1) (𝓝 (cap g 1 B)) := by
  apply mat_lim
  intro L
  obtain ⟨a,ha,c,e⟩ := ray_reduce B g L
  rw [c, height_one]
  exact (cone hs ha).congr' (UnitCalc.ev.mono fun _ hx => (e _ _ hx).symm)

def glint (w : ℂ) (g : SO) (B : Cloth m) : M4 :=
  (2 : ℂ) • (cap g 1 B - w • cap g SO.south B)

theorem poisson_high (B : Cloth m) (g : SO) {s : ℕ → ℂ} {w : ℂ}
    (hs : ∀ n, 1 ≤ (s n).re) (hsi : Tendsto (fun n => ‖s n‖) atTop atTop)
    (hw : Tendsto (fun n => wake (s n)) atTop (𝓝 w)) :
    Tendsto (fun n => poisson (s n) B (ray crest g)) atTop (𝓝 (glint w g B)) := by
  apply mat_lim
  intro L
  obtain ⟨a,ha,c,e⟩ := ray_reduce B g L
  have r (x : ℂ) : (2:ℂ) • x = x / crest := by
    rw [smul_eq_mul, crest]
    push_cast; ring
  rw [glint, map_smul, map_sub, map_smul, c, height_one, c, height_south, r]
  exact (high hs hsi crest_mem hw ha).congr (fun n => (e _ _ crest_mem).symm)

end

/-!
# Radial profile of the Poisson field

The Cartesian solution expressed in the same null frames (not yet in EF
gauge). This makes two points easy to see: that it respects the angular
cutoff, and what its asymptotics are.
-/

open Filter Matrix MeasureTheory Set Sphere
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tempo Aligned SOBo
sb_fix_matrix

section
variable {m : ℕ} {x : ℝ}

def drift (g : SO) : Cloud →L[ℂ] Cloud :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun h => g⁻¹*h, continuous_const.mul continuous_id⟩

theorem kernel_drift (s : ℂ) (hx : x ∈ Ioo 0 1) (g) :
    drift g (kernel s (ray x 1)) = kernel s (ray x g) := by
  apply ContinuousMap.ext
  intro h
  change kernel _ _ (g⁻¹*h) = _
  simpa only [one_mul, mul_inv_cancel_left] using
    (kernel_ray s hx 1 (g⁻¹*h)).trans (kernel_ray s hx g (g⁻¹*h)).symm

def catchMap (k : Kit m) : Cloud →L[ℂ] Source m :=
  (Source.pick m).comp (ContinuousLinearMap.pi fun g =>
    (pullC (P g)).comp ((shower (knit k)).comp (drift g)))

theorem catchMap_apply (k : Kit m) (c) : catchMap k c =
    Source.pick m (fun g => pullC (P g) (shower (knit k) (drift g c))) := rfl

@[no_expose] def collector : Cloud →L[ℂ] Kit m →L[ℂ] Source m :=
  let L : Kit m →ₗ[ℂ] Cloud →L[ℂ] Source m :=
    { toFun := catchMap
      map_add' := fun k l => ContinuousLinearMap.ext fun c => by
        rw [_root_.add_apply, catchMap_apply, catchMap_apply, catchMap_apply]
        simp only [map_add, _root_.add_apply]
        rw [← map_add]
        rfl
      map_smul' := fun z k => ContinuousLinearMap.ext fun c => by
        rw [_root_.smul_apply, catchMap_apply, catchMap_apply]
        simp only [map_smul, _root_.smul_apply]
        rw [← map_smul]
        rfl }
  L.toContinuousLinearMap.flip

def bulk (s : ℂ) (x : ℝ) : Kit m →L[ℂ] Source m :=
  collector (kernel s (ray x 1))

theorem bulk_diff (hx : x ∈ Ioo 0 1) :
    Differentiable ℂ (fun s => bulk (m := m) s x) :=
  collector.differentiable.comp (kernel_diff (ray_mem hx _))

theorem bulk_smooth (s : ℂ) (k : Kit m) (hx : x ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (fun x => bulk s x k) x :=
  ((catchMap k).restrictScalars ℝ).contDiff.contDiffAt.comp x
    ((kernel_smooth s (ray_mem hx 1)).comp (f := fun x => ray x 1)
      x (ray_smooth 1).contDiffAt)

def bulkPrime (s : ℂ) : Kit m →L[ℂ] Source m :=
  (-4*s-2) • bulk s crest + (4*s) • bulk (s+1) crest

private theorem prime_diff {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℂ → ℝ → X} (h : Differentiable ℂ (fun s => f s crest)) :
    Differentiable ℂ (fun s => (-4*s-2) • f s crest + (4*s) • f (s+1) crest) :=
  (((differentiable_id.const_mul _).sub_const _).smul h).add
    ((differentiable_id.const_mul _).smul (h.comp (differentiable_id.add_const 1)))

theorem bulkPrime_diff : Differentiable ℂ (bulkPrime (m := m)) :=
  prime_diff (bulk_diff crest_mem)

theorem bulk_deriv (s : ℂ) (k : Kit m) :
    HasDerivAt (fun x => bulk s x k) (bulkPrime s k) crest := by
  have d := ((catchMap k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt crest
    (kernel_crest s 1)
  rw [ContinuousLinearMap.coe_restrictScalars', map_add, map_smul, map_smul] at d
  exact d

/-- Pick from Cartesian samples written in the moving frame. -/
def scan (m : ℕ) : (SO → M4) →L[ℂ] Source m :=
  (Source.pick m).comp (ContinuousLinearMap.pi (fun g =>
    (pullC (P g)).comp (ContinuousLinearMap.proj g)))

theorem bulk_eq (hx : x ∈ Ioo 0 1) (s : ℂ) (k : Kit m) :
    bulk s x k = scan m (fun g => poisson s (knit k) (ray x g)) := by
  change catchMap k (kernel s (ray x 1)) = _
  rw [catchMap_apply]
  simp only [kernel_drift s hx]
  rfl

/-! ## Angular cutoff -/

theorem swap_frame {g h : SO} (e : SO.ang g = SO.ang h) (H : M4) :
    (rel4 g h)ᵀ * pullC (P g) H * rel4 g h = pullC (P h) H := by
  change pullC (angBlock (SO.rel g h)) _ = _
  rw [pullC_pullC, ← qp_rel e, ← Matrix.mul_assoc, pq, Matrix.one_mul]

theorem dress_left (g h : SO) (B : Cloth m) :
    pullC (P g) (dress (g*h) B) =
      pullC (Q h * P 1) (mirror nullMat (read (g*h) B)) := by
  rw [dress_eq, pullC_pullC]
  have e := qp_left h 1 g
  rw [mul_one] at e
  rw [e]

theorem poly_post (L : M4 →L[ℂ] M4) {f : SO → M4} (h : APoly m f) :
    APoly m (fun g => L (f g)) :=
  h.map (L.restrictScalars ℝ).toLinearMap

theorem poly_dress_left (h) (B : Cloth m) :
    APoly m (fun g => pullC (P g) (dress (g*h) B)) := by
  simp only [dress_left]
  apply poly_post
  apply poly_post
  exact (poly_read B).rot_right h

theorem poisson_left (hx : x ∈ Ioo 0 1) (s : ℂ) (B : Cloth m) (g : SO) :
    pullC (P g) (poisson s B (ray x g)) =
      ∫ h, kernel s (ray x 1) h • pullC (P g) (dress (g*h) B) ∂σ := by
  let F h := kernel s (ray x g) h • dress h B
  have hi : Integrable F σ :=
    integrable_cont ((kernel s (ray x g)).continuous.smul (continuous_dress B))
  rw [poisson, shower_int, ← (pullC (P g)).integral_comp_comm hi,
    ← integral_mul_left_eq_self (fun h => pullC (P g) (F h)) g]
  have e h : kernel s (ray x g) (g*h) = kernel s (ray x 1) h := by
    rw [← kernel_drift s hx]
    change kernel _ _ (g⁻¹ * _) = _
    rw [inv_mul_cancel_left]
  simp only [F, map_smul, e]

theorem poly_poisson (hx : x ∈ Ioo 0 1) (s : ℂ) (B : Cloth m) :
    APoly m (fun g => pullC (P g) (poisson s B (ray x g))) := by
  simp only [poisson_left hx]
  apply IsPoly.integral
  · exact .of_forall fun h =>
      poly_post (kernel s (ray x 1) h • ContinuousLinearMap.id ℂ M4) (poly_dress_left h B)
  · exact fun g => integrable_cont ((kernel s (ray x 1)).continuous.smul
      ((pullC (P g)).continuous.comp ((continuous_dress B).comp
        (continuous_const.mul continuous_id))))

theorem bulk_eval (hx : x ∈ Ioo 0 1) (s : ℂ) (k : Kit m) (g : SO) :
    Source.eval g (bulk s x k) = pullC (P g) (poisson s (knit k) (ray x g)) := by
  rw [bulk_eq hx]
  exact Source.eval_pick (poly_poisson hx _ _)
    (fun _ => pullC_symm _ (shower_symm (knit_symm _) _))
    (fun g h e => by rw [swap_frame e, ray, ray, e]) g

/-! ## Endpoints -/

def rim (k : Kit m) : Source m := scan m (fun g => cap g 1 (knit k))

theorem bulk_cone {s} (hs : 1 ≤ Complex.re s) (k : Kit m) :
    Tendsto (fun x => bulk s x k) (𝓝[<] 1) (𝓝 (rim k)) := by
  have h : Tendsto (fun x g => poisson s (knit k) (ray x g)) (𝓝[<] 1)
      (𝓝 (fun g => cap g 1 (knit k))) :=
    tendsto_pi_nhds.mpr fun g => poisson_cone _ g hs
  exact ((scan m).continuous.continuousAt.tendsto.comp h).congr'
    (UnitCalc.ev.mono fun _ hx => (bulk_eq hx _ _).symm)

theorem scan_snd (F : SO → M4) (u : Polar m)
    (e : ∀ g, (slots (pullC (P g) (F g))).2 = (Data.eval g u.1, u.2 g)) :
    (scan m F).2 = u := by
  change (Source.pick m (fun g => pullC (P g) (F g))).2 = u
  simp only [Source.pick_apply, Source.pickSlots_apply, e, Data.pick_eval, Angular.pick_val]

theorem rim_snd (k : Kit m) :
    (rim k).2 =
      (((2 : ℂ) • k.1.1.1, (2 : ℂ) • k.1.1.2.1, -k.1.1.2.2), k.1.2) :=
  scan_snd _ _ (fun g => (cap_tangent g k).trans (by
    simp [tangent, Data.eval_apply]))

def haze (w : ℂ) (k : Kit m) : Source m := scan m (fun g => glint w g (knit k))

theorem haze_zero (w : ℂ) : haze (m := m) w 0 = 0 := by
  simp only [haze, map_zero, glint, cap_zero, smul_zero, sub_zero]
  exact map_zero _

theorem haze_double (w : ℂ) (k : Kit m) :
    (2 : ℂ) • haze (w/2) k - haze w k = (2 : ℂ) • rim k := by
  rw [haze, haze, rim, ← map_smul, ← map_sub, ← map_smul]
  congr 1
  funext g
  simp only [Pi.smul_apply, Pi.sub_apply, glint]
  module

structure High (s : ℕ → ℂ) (w : ℂ) : Prop where
  pos : ∀ n, 1 ≤ (s n).re
  large : Tendsto (fun n => ‖s n‖) atTop atTop
  phase : Tendsto (fun n => wake (s n)) atTop (𝓝 w)

theorem vary {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : ℕ → X →L[ℂ] Y} {F : X → Y}
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    {x : ℕ → X} {a : X} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => f n (x n)) atTop (𝓝 (F a)) := by
  have ht := hx.sub (tendsto_const_nhds (x := a))
  rw [sub_self] at ht
  let b := Module.finBasis ℂ X
  have c i : Tendsto (fun n => b.repr (x n - a) i) atTop (𝓝 0) := by
    have d := (b.coord i).continuous_of_finiteDimensional.continuousAt.tendsto.comp ht
    rwa [map_zero] at d
  have d := tendsto_finsetSum Finset.univ (fun i _ => (c i).smul (h (b i)))
  simp only [zero_smul, Finset.sum_const_zero, ← map_smul, ← map_sum, b.sum_repr] at d
  simp only [map_sub] at d
  simpa only [zero_add, sub_add_cancel] using! d.add (h a)

variable {s : ℕ → ℂ} {w : ℂ}

theorem High.ne (h : High s w) (n) : s n ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le ((h.pos n).trans (Complex.re_le_norm _)))

theorem High.inv (h : High s w) : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_inv] using! h.large.inv_tendsto_atTop

theorem large_plus (h : Tendsto (fun n => ‖s n‖) atTop atTop) :
    Tendsto (fun n => ‖s n+1‖) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-1) h)
  have d := norm_sub_le (s n + 1) 1
  rw [add_sub_cancel_right, norm_one] at d
  linarith only [d]

theorem High.plus (h : High s w) : High (fun n => s n + 1) (w/2) where
  pos n := by rw [Complex.add_re, Complex.one_re]; linarith only [h.pos n]
  large := large_plus h.large
  phase := by simpa only [wake_step] using! h.phase.div_const 2

variable {k : ℕ → Kit m} {a : Kit m}

theorem bulk_high (h : High s w) (hk : Tendsto k atTop (𝓝 a)) :
    Tendsto (fun n => bulk (s n) crest (k n)) atTop (𝓝 (haze w a)) := by
  refine vary (fun k₀ => ?_) hk
  simp_rw [bulk_eq crest_mem]
  have d : Tendsto (fun n g => poisson (s n) (knit k₀) (ray crest g)) atTop
      (𝓝 (fun g => glint w g (knit k₀))) :=
    tendsto_pi_nhds.mpr fun g => poisson_high _ g h.pos h.large h.phase
  exact (scan m).continuous.continuousAt.tendsto.comp d

theorem bulkPrime_high (h : High s w) (hk : Tendsto k atTop (𝓝 a)) :
    Tendsto (fun n => ((1:ℂ)/2) • ((s n)⁻¹ • bulkPrime (s n) (k n))) atTop
      (𝓝 ((2:ℂ) • rim a - haze w a)) := by
  have c : Tendsto (fun n => 2 + (s n)⁻¹) atTop (𝓝 2) := by simpa using! h.inv.const_add 2
  rw [← haze_double w a, sub_sub, ← two_smul ℂ]
  refine (((bulk_high h.plus hk).const_smul (2:ℂ)).sub (c.smul (bulk_high h hk))).congr ?_
  intro n
  rw [bulkPrime, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, ← smul_assoc, smul_add,
    smul_smul, smul_smul]
  have e : ((1:ℂ)/2 * (s n)⁻¹) * (-4*s n-2) = -(2+(s n)⁻¹) := by
    field_simp [h.ne]; ring
  have e' : ((1:ℂ)/2 * (s n)⁻¹) * (4*s n) = 2 := by field_simp [h.ne]; ring
  rw [smul_eq_mul, e, e', neg_smul, sub_eq_neg_add]

end

/-!
## EF conversion and interface with FlatPatch

We will build fields whose arrays in the P-frame are "fitted": the ww
and w-angular slots vanish and the nw slot equals half angular trace.
Then conversion between tangent slots and EF variables is just diagonal.
-/

def strip : Set ℝ := Ioo (2/5) 1

theorem crest_strip : crest ∈ strip := by unfold crest; constructor <;> norm_num

theorem strip_pos {x} (hx : x ∈ strip) : 0 < x :=
  lt_trans (by norm_num) hx.1

theorem strip_inner {x} (hx : x ∈ strip) : x ∈ Ioo 0 1 := ⟨strip_pos hx, hx.2⟩

theorem spanX_crest : spanX (-4) = crest := by norm_num [spanX, crest]

theorem spanX_strip {y} (hy : y ∈ belt) : spanX y ∈ strip := by
  have hn : y < 0 := hy.2.trans (by norm_num)
  exact ⟨(lt_div_iff_of_neg hn).mpr (by linarith only [hy.1]),
    (div_lt_iff_of_neg hn).mpr (by linarith only [hy.2])⟩

theorem garden_ray (s y : ℝ) (g : SO) :
    garden.atFrame (s,y) g = Real.exp (-s) • ray (spanX y) g := by
  funext a
  cases a using Fin.cases <;>
    simp [Panel.atFrame, garden, ray, spanX] <;> ring

variable {m : ℕ}

/-- Complete tangent data by enforcing the three gauge conditions. -/
def fit (u : Polar m) : Source m :=
  ((0, u.1.1, 0), u)

section

/-- Diagonal map on tangent slots. -/
def grade (a b c d : ℂ) : Polar m →L[ℂ] Polar m :=
  ((a • ContinuousLinearMap.id ℂ _).prodMap
    ((b • ContinuousLinearMap.id ℂ _).prodMap (c • ContinuousLinearMap.id ℂ _))).prodMap
      (d • ContinuousLinearMap.id ℂ _)

def translate (y : ℂ) : Polar m →L[ℂ] Polar m :=
  grade (1/2) (y^2/8) (y/2) 1

def translateD (y : ℂ) : Polar m →L[ℂ] Polar m :=
  grade 0 (y/4) (1/2) 0

theorem translate_apply (y : ℂ) (u : Polar m) :
    translate y u =
      (((1/2 : ℂ) • u.1.1, (y^2/8) • u.1.2.1, (y/2) • u.1.2.2), u.2) :=
  Prod.ext rfl (one_smul ..)

theorem translateD_apply (y : ℂ) (u : Polar m) :
    translateD y u =
      ((0, (y/4) • u.1.2.1, (1/2 : ℂ) • u.1.2.2), 0) :=
  Prod.ext (Prod.ext (zero_smul ..) rfl) (zero_smul ..)

end

section

def turnRow (y : ℝ) (f : Ix → ℂ) : Ix → ℂ :=
  row4 (f 0 * (y/2) + f 1 * (-y-2)) (f 1 * (-2/y)) (fun i => f (eye i))

private theorem turn_dot (y : ℝ) (f : Ix → ℂ) (j) :
    ∑ i, f i * complexMat (changeEF y) i j = turnRow y f j := by
  let A := changeEF y
  have h0 : A 0 = pack4 (y/2) 0 0 := rfl
  have h1 : A 1 = pack4 (-y-2) (-2/y) 0 := rfl
  have ht i : A (eye i) = pack4 0 0 ((1 : Mat 2 2) i) := blocks_succ_succ ..
  have t a b v i : pack4 a b v (eye i) = v i := rfl
  change ∑ i, f i * (A i j : ℂ) = _
  rw [frame_sum]
  cases j using frame_cases <;>
    simp [h0, h1, ht, t, turnRow, Matrix.one_apply]
  rename_i i
  fin_cases i <;> simp

theorem turn_pull (y : ℝ) (H : M4) (i j) :
    pullC (changeEF y) H i j =
      turnRow y (fun k => turnRow y (H k) j) i := by
  rw [pullC_apply, Matrix.mul_assoc, mul_apply, ← turn_dot]
  exact Finset.sum_congr rfl fun k _ => by rw [transpose_apply, mul_apply, turn_dot, mul_comm]

def grid4 (yy sy : ℂ) (ya : CV 2) (t ss : ℂ) (sa : CV 2) (tf : CMat 2 2) : M4 :=
  Matrix.of (row4 (row4 ss sy sa) (row4 sy yy ya)
    (fun i => row4 (sa i) (ya i) ((tf + t • 1) i)))

private theorem turn_grid {y} (hy : y ≠ (0:ℝ)) (t n : ℂ) (a) (T) :
    pullC (changeEF y) (grid4 0 t 0 t n a T) =
      grid4 0 (-t) 0 t
        (2 * ((y:ℂ)^2/8*n) + 4 * qFlat y * (1/2*t)) (((y:ℂ)/2) • a) T := by
  ext i j
  rw [turn_pull]
  have e : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  cases i using frame_cases <;> cases j using frame_cases <;>
    simp only [grid4, turnRow, row4_zero, row4_one, row4_eye, Pi.smul_apply, of_apply,
      Pi.zero_apply, zero_mul, add_zero, smul_eq_mul, qFlat]
  all_goals first | exact mul_comm .. | (push_cast; field_simp <;> ring)

theorem source_grid (u : Source m) (g) :
    Source.eval g u = grid4 (u.1.1 g) (u.1.2.1 g) (u.1.2.2 g)
      (u.2.1.1 g) (u.2.1.2.1 g) (u.2.1.2.2 g) (u.2.2 g) := rfl

theorem fit_ef {y} (hy : y ≠ (0:ℝ)) (u : Polar m) (g) :
    pullC (changeEF y) (Source.eval g (fit u)) =
      Polar.eval (qFlat y) g (translate y u) := by
  simp only [fit, source_grid, Polar.eval_apply, Polar.asSource_apply, translate_apply,
    Angular.zero_apply, Angular.add_apply, Angular.smul_apply, smul_eq_mul]
  rw [turn_grid hy,
    show (2 : ℂ) * (1/2 * (u.1.1 g)) = u.1.1 g by ring,
    show (-2 : ℂ) * (1/2 * (u.1.1 g)) = -(u.1.1 g) by ring]

end

theorem pullC_smul (r : ℝ) (A : Mat 4 4) (H : M4) :
    pullC (r • A) H = r^2 • pullC A H := by
  have e : complexMat (r • A) = r • complexMat A := by
    ext; exact Complex.ofReal_mul ..
  rw [pullC_apply, e, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, pullC_apply, sq]

/-! EF state lift. -/

def bindState (l : ℂ) : (Polar m × Polar m) →L[ℂ] State m :=
  let a : (Polar m × Polar m) →L[ℂ] Polar m := ContinuousLinearMap.fst ..
  let b : (Polar m × Polar m) →L[ℂ] Polar m := ContinuousLinearMap.snd ..
  a.prod (((ContinuousLinearMap.fst ..).comp b).prod
    (((ContinuousLinearMap.snd ..).comp b) + l • (ContinuousLinearMap.snd ..).comp a))

theorem bindState_apply (l : ℂ) (u v : Polar m) :
    bindState l (u,v) = (u,v.1,v.2 + l • u.2) := rfl

theorem duBind (l) (u v : Polar m) : du l (bindState l (u,v)) = v := by
  simp [bindState_apply, du_apply]

theorem grade_apply (a b c d : ℂ) (u : Polar m) :
    grade a b c d u = ((a • u.1.1, b • u.1.2.1, c • u.1.2.2), d • u.2) := rfl

theorem grade_expand (y : ℂ) : translate (m := m) y =
    grade (1/2) 0 0 1 + (y^2/8) • grade 0 1 0 0 + (y/2) • grade 0 0 1 0 := by
  exact ContinuousLinearMap.ext fun u => by simp [grade_apply, translate]

theorem grade_expandD (y : ℂ) : translateD (m := m) y =
    (y/4) • grade 0 1 0 0 + (1/2 : ℂ) • grade 0 0 1 0 :=
  ContinuousLinearMap.ext fun u => by simp [grade_apply, translateD]

theorem grade_deriv (y : ℝ) :
    HasDerivAt (fun r : ℝ => translate (m := m) r) (translateD y) y := by
  rw [grade_expandD]
  simp_rw [grade_expand]
  have d := (hasDerivAt_id' y).ofReal_comp
  have p : HasDerivAt (fun x : ℝ => (x : ℂ)^2 / 8) (y / (4:ℂ)) y := by
    convert! (d.pow 2).div_const _ using 1
    push_cast; ring
  have q : HasDerivAt (fun x : ℝ => (x : ℂ)/2) (1/2 : ℂ) y :=
    d.div_const _
  exact ((p.smul_const _).const_add _).add (q.smul_const _)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {a : ℝ → E →L[ℂ] F} {a' : E →L[ℂ] F} {b : ℝ → E} {b' : E} {y : ℝ}

theorem deriv_capp (ha : HasDerivAt a a' y) (hb : HasDerivAt b b' y) :
    HasDerivAt (fun t => a t (b t)) (a' (b y) + a y b') y :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).hasFDerivAt.comp_hasDerivAt y ha).clm_apply hb

theorem smooth_capp {n} (ha : ContDiffAt ℝ n a y) (hb : ContDiffAt ℝ n b y) :
    ContDiffAt ℝ n (fun t => a t (b t)) y :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).contDiff.contDiffAt.comp y ha).clm_apply hb

end

theorem grade_smooth : ContDiff ℝ ∞ (fun y : ℝ => translate (m := m) y) := by
  simp_rw [grade_expand]
  have d : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

def crestState : (Polar m × Polar m) →L[ℂ] State m :=
  let a : (Polar m × Polar m) →L[ℂ] Polar m := ContinuousLinearMap.fst ..
  let b : (Polar m × Polar m) →L[ℂ] Polar m := ContinuousLinearMap.snd ..
  (bindState (1/4)).comp (((translate (-4)).comp a).prod
    (((translateD (-4)).comp a) + (translate (-4)).comp ((1/8 : ℂ) • b)))

theorem crestState_eq (u v : Polar m) : crestState (u,v) =
    bindState (1/4) (translate (-4) u, translateD (-4) u + translate (-4) ((1/8:ℂ) • v)) := rfl

def fieldEF (t : ℝ → Polar m) (y : ℝ) : Polar m :=
  translate y (t (spanX y))

def stateEF (t : ℝ → Polar m) (y : ℝ) : State m :=
  bindState (lFlat y) (fieldEF t y, deriv (fieldEF t) y)

variable {t : ℝ → Polar m}

theorem stateEF_crest {v : Polar m} (d : HasDerivAt t v crest) :
    stateEF t (-4) = crestState (t crest,v) := by
  have hx : HasDerivAt spanX (1/8) (-4) := by
    convert! (hasDerivAt_const _ (-2:ℝ)).div (hasDerivAt_id' (-4)) (by norm_num) using 1
    norm_num
  rw [← spanX_crest] at d
  have ht : HasDerivAt (fun y => t (spanX y)) ((1/8:ℂ) • v) (-4) := by
    rw [show (1/8:ℂ) = ((1/8:ℝ) : ℂ) from by norm_num, Complex.coe_smul]
    exact d.scomp _ hx
  have e := (deriv_capp (grade_deriv _) ht).deriv
  rw [stateEF, show deriv (fieldEF t) _ = _ from e, fieldEF, crestState_eq,
    show lFlat (-4) = 1/4 from by norm_num [lFlat], spanX_crest]
  push_cast
  rfl

theorem tendsto_capp {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {l : Filter α}
    {A : α → E →L[ℂ] F} {a : E →L[ℂ] F} {B : α → E} {b : E}
    (h : Tendsto A l (𝓝 a)) (k : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => A i (B i)) l (𝓝 (a b)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (a,b)).comp (h.prodMk_nhds k)

theorem stateEF_fst (y) :
    (stateEF t y).1 = translate y (t (spanX y)) := by
  rw [stateEF, bindState_apply]
  rfl

theorem stateEF_end {u} (h : Tendsto t (𝓝[<] 1) (𝓝 u)) :
    Tendsto (fun y => (stateEF t y).1) (𝓝[<] (-2)) (𝓝 (translate (-2) u)) := by
  have hx : Tendsto spanX (𝓝[<] (-2)) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← show spanX (-2) = 1 from by norm_num [spanX]]
      exact (continuousAt_const.div continuousAt_id (by norm_num)).continuousWithinAt
    · have ev : ∀ᶠ y in 𝓝[<] (-2), y ∈ belt := Ioo_mem_nhdsLT (by norm_num)
      exact ev.mono fun _ hy => (spanX_strip hy).2
  rw [show (-2:ℂ) = ((-2:ℝ):ℂ) from by norm_num]
  simp only [stateEF_fst]
  have d : Tendsto (fun y => t (spanX y)) (𝓝[<] (-2)) (𝓝 u) := h.comp hx
  exact tendsto_capp grade_smooth.continuous.continuousAt.continuousWithinAt.tendsto d

structure RayPatch (z : ℂ) (t : ℝ → Polar m) : Prop where
  smooth : ∀ x ∈ strip, ContDiffAt ℝ ∞ t x
  physical : ∃ h, Solves z h ∧ ∀ x ∈ strip, ∀ g,
    pullC (P g) (h (ray x g)) = Source.eval g (fit (t x))

theorem belt_ne {y} (hy : y ∈ belt) : y ≠ 0 := (hy.2.trans (by norm_num)).ne

theorem RayPatch.flat {z} (h : RayPatch z t) : FlatPatch z (stateEF t) := by
  have d y (hy : y ∈ belt) : ContDiffAt ℝ ∞ (fieldEF t) y :=
    smooth_capp grade_smooth.contDiffAt
      ((h.smooth _ (spanX_strip hy)).comp y (contDiffAt_const.div contDiffAt_id (belt_ne hy)))
  refine ⟨fun y hy => ContDiffAt.contDiffWithinAt ?_, ?_, ?_⟩
  · have l : ContDiffAt ℝ ∞ (fun y => (lFlat y : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_const.div contDiffAt_id.neg
        (neg_ne_zero.mpr (belt_ne hy)))
    have e := (d y hy).derivWithin (m := ∞) (by simp)
    unfold stateEF
    simp only [bindState_apply]
    exact (d y hy).prodMk (e.fst.prodMk (e.snd.add (l.smul (d y hy).snd)))
  · intro y hy
    rw [stateEF, duBind]
    exact ((d y hy).differentiableAt (by simp)).hasDerivAt
  · obtain ⟨f,hf,e⟩ := h.physical
    refine ⟨f,hf.scale,fun i => ⟨fun _ hp => hf.real i hp, fun y hy s g => ?_⟩⟩
    have hx := spanX_strip hy
    rw [Function.comp_apply, ← realMat_pullC, garden_ray,
      garden_frame s y (belt_ne hy), hf.scale _ (ray_mem (strip_inner hx) _),
      pullC_smul, ← pullC_pullC, map_smul, map_smul, e _ hx, map_smul, fit_ef (belt_ne hy),
      Complex.ofReal_neg, mul_neg, ← neg_mul]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris
