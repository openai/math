module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Stabilizer
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
Kernel for weight-one Eisenstein series. Estimates.
Centered cancellation and the sound-domain estimate.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter UpperHalfPlane
open scoped Topology Real ComplexConjugate ModularForm MatrixGroups
attribute [local instance] seven_prime

section Kernel

/-! ## Domain in the complex parameter -/

def sound : Set ℂ := {s | -1/4 < s.re ∧ ‖s‖ < 9}

def high : Set ℂ := {s | 7 < s.re ∧ ‖s‖ < 9}

lemma sound_open : IsOpen sound :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)

lemma lower : high ⊆ sound := fun _ hs => ⟨lt_trans (by norm_num) hs.1, hs.2⟩

lemma sound_zero : (0 : ℂ) ∈ sound := ⟨by norm_num, by norm_num⟩

variable {s : ℂ}

lemma sound_conj (h : s ∈ sound) : conj s ∈ sound := ⟨h.1, by simpa using h.2⟩

lemma high_conj (h : s ∈ high) : conj s ∈ high := ⟨h.1, by simpa using h.2⟩

lemma roll (f g : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f sound) (hg : AnalyticOnNhd ℂ g sound)
    (h : ∀ s ∈ high, f s = g s) {s} (hs : s ∈ sound) : f s = g s := by
  have h8 : 8 ∈ high := ⟨by norm_num, by norm_num⟩
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg ?_ (lower h8) ?_ hs
  · exact ((convex_halfSpace_gt Complex.reCLM.isLinear (-1/4)).inter
      (by simpa [Metric.ball] using! convex_ball (0 : ℂ) 9)).isPreconnected
  · have ho : IsOpen high :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
    filter_upwards [ho.mem_nhds h8] using h

/-! ## Weights -/

abbrev RowZ := Fin 2 → ℤ

def U (z : ℍ) : ℝ := radius z + 2
def M (u : RowZ) : ℝ := max 1 ‖u‖
def tax (u : RowZ) : ℝ := (M u) ^ (-(5/2):ℝ)

lemma U_poly : Poly radius U := (Poly.refl _).add (Poly.const _ _)

lemma U_cont : Continuous U :=
  ((continuous_coe.norm.add (continuous_im.inv₀ fun z => z.im_pos.ne')).add continuous_const)

variable (u : RowZ) (z : ℍ)

lemma norm_le_U : ‖(z : ℂ)‖ ≤ U z := by unfold U radius; linarith [inv_pos.mpr z.im_pos]

lemma im_le_U : z.im ≤ U z := (Complex.im_le_norm z).trans (norm_le_U z)

lemma inv_le_U : z.im⁻¹ ≤ U z := by unfold U radius; linarith [norm_nonneg (z : ℂ)]

lemma one_le_U : 1 ≤ U z := by
  unfold U radius; linarith [norm_nonneg (z : ℂ), inv_pos.mpr z.im_pos]

lemma U_pos : 0 < U z := lt_of_lt_of_le zero_lt_one (one_le_U z)

lemma one_le_M : 1 ≤ M u := le_max_left _ _

lemma M_pos : 0 < M u := lt_of_lt_of_le zero_lt_one (one_le_M u)

lemma tax_pos : 0 < tax u := Real.rpow_pos_of_pos (M_pos u) _

lemma M_eq {u : RowZ} (hu : u ≠ 0) : M u = ‖u‖ := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  refine max_eq_right ((norm_le_pi_norm u i).trans' ?_)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

lemma sum_tax : Summable tax := by
  apply (EisensteinSeries.summable_one_div_norm_rpow (k := 5/2) (by norm_num)).congr_cofinite
  filter_upwards [eventually_cofinite_ne (0 : RowZ)] with u hu
  rw [tax, M_eq hu]

/-! ## Denominators -/

def den (u : RowZ) (z : ℍ) : ℂ := u 0 * (z:ℂ) + u 1

lemma den_cont : Continuous (den u) := by unfold den; fun_prop

lemma norm_le_den : ‖u‖ ≤ U z ^ 2 * ‖den u z‖ := by
  let D := ‖den u z‖
  have hd : 0 ≤ D := norm_nonneg _
  have hc : ‖(u 0 : ℂ)‖ ≤ z.im⁻¹ * D := by
    rw [le_inv_mul_iff₀ z.im_pos]
    simpa [D, den, abs_mul, abs_of_pos z.im_pos, mul_comm] using Complex.abs_im_le_norm (den u z)
  refine (pi_norm_le_iff_of_nonempty _).mpr (Fin.forall_fin_two.mpr ⟨?_,?_⟩)
  · rw [Int.norm_eq_abs, ← Complex.norm_intCast]
    exact hc.trans (mul_le_mul_of_nonneg_right ((inv_le_U z).trans (le_self_pow₀
      (one_le_U z) (by decide))) hd)
  · rw [Int.norm_eq_abs, ← Complex.norm_intCast,
      show (u 1:ℂ) = den u z - u 0 * (z:ℂ) by unfold den; ring]
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    calc
      _ ≤ D + z.im⁻¹ * D * ‖(z : ℂ)‖ := by gcongr
      _ = (1 + z.im⁻¹ * ‖(z : ℂ)‖) * D := by ring
      _ ≤ U z ^ 2 * D := by
        apply mul_le_mul_of_nonneg_right _ hd
        unfold U radius
        nlinarith [norm_nonneg (z:ℂ), inv_pos.mpr z.im_pos]

lemma den_ne {u : RowZ} (hu : u ≠ 0) : den u z ≠ 0 := by
  intro e
  have hb := norm_le_den u z
  simp [e] at hb
  exact hu hb

/-! ## Kernel -/

def pitch (u : RowZ) (z : ℍ) : ℝ :=
  Real.log z.im - 2 * Real.log ‖den u z‖

def K (u : RowZ) (s : ℂ) (z : ℍ) : ℂ :=
  Complex.exp (s * pitch u z) / den u z

@[simp] lemma K_zero : K 0 s z = 0 := by simp [K, den]

lemma K_zero_param : K u 0 z = (den u z)⁻¹ := by simp [K]

lemma K_cont : Continuous (K u s) := by
  by_cases hu : u = 0
  · rw [hu, show K 0 s = _ from funext (fun z => K_zero z)]
    exact continuous_const
  have h : Continuous (pitch u) :=
    (continuous_im.log (fun z => z.im_pos.ne')).sub
      (continuous_const.mul ((den_cont u).norm.log (fun z => norm_ne_zero_iff.mpr (den_ne z hu))))
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp h)).cexp).div (den_cont u) (fun z => den_ne z hu)

lemma K_analytic : AnalyticAt ℂ (fun r => K u r z) s :=
  ((analyticAt_id.mul analyticAt_const).cexp.div_const)

open Real in
lemma K_height {s : ℂ} (hs : s ∈ sound) (u : RowZ) (z : ℍ)
    {q m : ℝ} (hq : q ≤ 1 + 2 * s.re) (hm : 1 ≤ m) (hmu : m ≤ M u) :
    ‖K u s z‖ ≤ U z ^ 47 * m ^ (-q) := by
  have hm' := lt_of_lt_of_le zero_lt_one hm
  have hu' := U_pos z
  by_cases h : u = 0
  · simp only [h, K_zero, norm_zero]
    positivity
  have hd := norm_pos_iff.mpr (den_ne z h)
  rw [K, norm_div, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, rpow_def_of_pos hm']
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) hd.ne', log_mul (by positivity) (by positivity),
    log_pow, log_exp, log_exp, pitch]
  have hw := log_le_log hm' ((show m ≤ ‖u‖ from (M_eq h) ▸ hmu).trans (norm_le_den u z))
  rw [log_mul (by positivity) hd.ne', log_pow] at hw
  have hr : -1/4 < s.re := hs.1
  have hs9 := (Complex.re_le_norm s).trans hs.2.le
  have hb : s.re * log z.im ≤ 9 * log (U z) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply mul_le_mul ((Complex.abs_re_le_norm s).trans hs.2.le) _ (abs_nonneg _) (by norm_num)
    have hi := log_le_log (inv_pos.mpr z.im_pos) (inv_le_U z)
    rw [log_inv] at hi
    exact abs_le.mpr ⟨by linarith, log_le_log z.im_pos (im_le_U z)⟩
  have h1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1 + 2 * s.re by linarith)
  have h2 := mul_le_mul_of_nonneg_right hs9 (log_nonneg (one_le_U z))
  have h3 := mul_le_mul_of_nonneg_right hq (log_nonneg hm)
  push_cast at h1 ⊢
  linarith only [hb,h1,h2,h3]

lemma K_high (hs : s ∈ high) : ‖K u s z‖ ≤ U z ^ 47 * tax u :=
  K_height (lower hs) u z (by linarith [hs.1]) (one_le_M u) le_rfl

lemma K_summable (hs : s ∈ high) : Summable (fun u : RowZ => K u s z) :=
  (sum_tax.mul_left _).of_norm_bounded (fun u => K_high u z hs)

/-! ## Transformation -/

abbrev GroupZ := SL(2,ℤ)

lemma im_move (g : GroupZ) (z : ℍ) :
    (g • z).im = z.im / ‖factor g z‖^2 := by
  rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  rfl

lemma coe_move (g : GroupZ) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = (g 0 0 * (z:ℂ) + g 0 1) / factor g z := by
  rw [factor_eq, specialLinearGroup_apply]
  simp

def move (g : GroupZ) : Equiv.Perm RowZ where
  toFun u := Matrix.vecMul u (g : Matrix (Fin 2) (Fin 2) ℤ)
  invFun u := Matrix.vecMul u ((g⁻¹ : GroupZ) : Matrix (Fin 2) (Fin 2) ℤ)
  left_inv u := by
    dsimp only
    rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul]
    simp
  right_inv u := by
    dsimp only
    rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul]
    simp

lemma move_eq (g : GroupZ) (u : RowZ) (i : Fin 2) :
    move g u i = u 0 * g 0 i + u 1 * g 1 i := by
  simp [move, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma move_zero (g : GroupZ) : move g 0 = 0 := by simp [move]

lemma unmove (g : GroupZ) : (move g).symm = move g⁻¹ := Equiv.ext fun _ => rfl

lemma den_move (u : RowZ) (g : GroupZ) (z : ℍ) :
    den (move g u) z = den u (g • z) * factor g z := by
  rw [den, den, coe_move, move_eq, move_eq]
  push_cast
  rw [add_mul _ _ (factor g z), mul_assoc _ _ (factor g z), div_mul_cancel₀ _ (factor_ne g z), factor_eq]
  ring

open Real in
lemma K_move (u : RowZ) (g : GroupZ) (s : ℂ) (z : ℍ) :
    K u s (g • z) = K (move g u) s z * factor g z := by
  by_cases hu : u = 0
  · simp [hu, move_zero]
  have hd := norm_ne_zero_iff.mpr (den_ne (g • z) hu)
  have hj := norm_ne_zero_iff.mpr (factor_ne g z)
  have e : pitch u (g • z) = pitch (move g u) z := by
    rw [pitch, pitch, im_move, den_move, norm_mul, log_mul hd hj,
      log_div z.im_pos.ne' (pow_ne_zero _ hj), log_pow]
    push_cast
    ring
  rw [K, K, e, den_move, ← div_div, div_mul_cancel₀ _ (factor_ne g z)]

lemma slash_k_iff (g : GroupZ) (k : ℤ) (f p : ℍ → ℂ) :
    f ∣[k] g = p ↔ ∀ z, f (g • z) = p z * factor g z ^ k := by
  rw [funext_iff]
  refine forall_congr' fun z => ?_
  rw [ModularForm.SL_slash_apply]
  change _ * factor g z ^ (-k) = _ ↔ _
  rw [zpow_neg, ← div_eq_mul_inv, div_eq_iff (zpow_ne_zero _ (factor_ne g z))]

lemma slash_two_iff (g : GroupZ) (f p : ℍ → ℂ) :
    f ∣[(2:ℤ)] g = p ↔ ∀ z, f (g • z) = p z * factor g z ^ 2 :=
  slash_k_iff ..

lemma exp_logr {a : ℝ} (ha : 0 < a) (s : ℂ) :
    Complex.exp (s * Real.log a) = (a:ℂ)^s := by
  rw [mul_comm, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.ofReal_log ha.le]

lemma K_level (u v : RowZ) (h₀ : v 0 = 32 * u 0) (h₁ : v 1 = u 1)
    (s : ℂ) (z z' : ℍ) (hz : (z':ℂ) = 32 * z) :
    K v s z = (32:ℂ)^(-s) * K u s z' := by
  have e : den u z' = den v z := by unfold den; rw [hz,h₀,h₁]; push_cast; ring
  have t : z'.im = 32 * z.im := by simp [← coe_im,hz]
  have p : pitch v z = -Real.log 32 + pitch u z' := by
    rw [pitch,pitch,e,t,Real.log_mul (by norm_num) z.im_pos.ne']
    ring
  rw [K,K,p,e, Complex.ofReal_add, Complex.ofReal_neg, mul_add, mul_neg, ← neg_mul,
    Complex.exp_add, exp_logr (by norm_num), Complex.ofReal_ofNat, mul_div_assoc]

lemma K_axis (j : ℕ+) (u : RowZ) (h₀ : u 0 = 0) (h₁ : u 1 = j) (s : ℂ) (z : ℍ) :
    K u s z = ((z.im:ℂ)^s) / (j:ℂ)^(1+2*s) := by
  have e : den u z = j := by simp [den,h₀,h₁]
  have hj : (j:ℂ) ≠ 0 := by exact_mod_cast j.pos.ne'
  rw [K,pitch,e, Complex.norm_natCast, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_sub, ← mul_assoc, mul_comm s 2, Complex.exp_sub,
    exp_logr z.im_pos, exp_logr (by positivity), Complex.ofReal_natCast, div_div,
    Complex.cpow_add _ _ hj, Complex.cpow_one, mul_comm _ (j:ℂ)]

end Kernel

section Center

open Set

private lemma quadratic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hc : IsCompact D) (hv : Convex ℝ D)
    {f : E → ℂ} (hf : ∀ x ∈ D, ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D, ∀ y ∈ D,
      ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ C * ‖y-x‖^2 := by
  have hd x hx := (hf x hx).fderiv_right (m := 1) (by norm_num)
  obtain ⟨c,hb⟩ := hc.exists_bound_of_continuousOn fun x hx =>
    ((hd x hx).continuousAt_fderiv (by simp)).continuousWithinAt
  refine ⟨|c|, abs_nonneg _, fun x hx y hy => ?_⟩
  rw [sq, ← mul_assoc]
  refine (hv.inter (convex_closedBall x ‖y-x‖)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hf z hz.1).differentiableAt (by norm_num))
    (fun z hz => ?_) ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
    ⟨hy, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have h : ‖z-x‖ ≤ ‖y-x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
  exact (hv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).differentiableAt (by simp)) hb hx hz.1).trans
    (mul_le_mul (le_abs_self _) h (norm_nonneg _) (abs_nonneg _))

def off (j : Fin 7) : ℤ := j.val - 3

structure Palette where
  ink : Fin 7 → ℂ
  size : ∀ j, ‖ink j‖ ≤ 1
  low : ∑ j, ink j = 0
  slope : ∑ j, ink j * off j = 0

private lemma off_le (j : Fin 7) : ‖(off j : ℂ)‖ ≤ 3 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (show |off j| ≤ 3 by unfold off; rw [abs_le]; omega)

private lemma small (v : ℂ) (hv : ‖v‖ ≤ 1/2) : 1 + v ≠ 0 := by
  intro e
  rw [show v = -1 by linear_combination e] at hv
  norm_num at hv

private def tailFrac (p : ℂ × ℂ) : ℂ :=
  Complex.exp (p.1 * (-2 * Real.log ‖1 + p.2‖)) / (1 + p.2)

private lemma reg_tailFrac (p : ℂ × ℂ) (hp : ‖p.2‖ ≤ 1/2) :
    ContDiffAt ℝ 2 tailFrac p := by
  have h := small _ hp
  unfold tailFrac
  have hb : ContDiffAt ℝ 2 (fun q : ℂ × ℂ => 1 + q.2) p := by fun_prop
  have hd := (hb.norm ℝ h).log (norm_ne_zero_iff.mpr h)
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp p hd
  simp only [div_eq_mul_inv]
  exact (contDiffAt_id.fst.mul (contDiffAt_const.mul hc)).cexp.mul (hb.inv h)

private lemma frac_estimate (P : Palette) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ sound, ∀ w : ℂ, ‖w‖ ≤ 1/6 →
      ‖∑ j, P.ink j * tailFrac (s, off j * w)‖ ≤ C * ‖w‖^2 := by
  obtain ⟨C,hc,h⟩ := quadratic ((isCompact_closedBall (0:ℂ) 9).prod (isCompact_closedBall 0 (1/2)))
    ((convex_closedBall ..).prod (convex_closedBall ..))
    (fun p hp => reg_tailFrac p (by simpa [Metric.mem_closedBall] using hp.2))
  refine ⟨7 * C * 9, by positivity, fun s hs w hw => ?_⟩
  let D := fderiv ℝ tailFrac (s, 0) (0,w)
  calc
    _ = ‖∑ j, P.ink j * (tailFrac (s, off j * w) - tailFrac (s,0) - off j * D)‖ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul,
        P.low, P.slope, zero_mul, sub_zero]
    _ ≤ ∑ _j : Fin 7, C * (3 * ‖w‖)^2 := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
      have hj : ‖(off j:ℂ) * w‖ ≤ 3 * ‖w‖ := by rw [norm_mul]; gcongr; exact off_le j
      have hs' : s ∈ Metric.closedBall 0 9 := by simpa [Metric.mem_closedBall] using hs.2.le
      have h₀ := h (s,0) ⟨hs', by norm_num [Metric.mem_closedBall]⟩
        (s, off j * w) ⟨hs', by simp only [Metric.mem_closedBall, dist_zero_right]; linarith⟩
      have e : fderiv ℝ tailFrac (s,0) ((s, off j * w) - (s,0)) = off j * D := by
        rw [show (s, off j * w) - (s,0) = off j • ((0:ℂ),w) by ext <;> simp, map_zsmul,
          zsmul_eq_mul]
      rw [e, Prod.norm_def] at h₀
      simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, sub_zero,
        max_eq_right (norm_nonneg _)] at h₀
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (P.size j)).trans (h₀.trans (by gcongr))
    _ = _ := by simp; ring

def pack (u : RowZ) (j : Fin 7) : RowZ :=
  ![7 * u 0 + off j, 7 * u 1]

@[simp] lemma pack_zero (u : RowZ) (j : Fin 7) : pack u j 0 = 7 * u 0 + off j := rfl

@[simp] lemma pack_one (u : RowZ) (j : Fin 7) : pack u j 1 = 7 * u 1 := rfl

private lemma norm_pack (u : RowZ) (j : Fin 7) : ‖u‖ ≤ ‖pack u j‖ := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => (norm_le_pi_norm _ i).trans' ?_
  rw [Int.norm_eq_abs, Int.norm_eq_abs]
  exact_mod_cast (show |u i| ≤ |pack u j i| from by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, pack_zero, pack_one, off]
    · simp only [abs_eq_max_neg]
      omega
    · simp only [abs_eq_max_neg]
      omega)

private lemma M_pack (u : RowZ) (j : Fin 7) : M u ≤ M (pack u j) :=
  max_le_max le_rfl (norm_pack ..)

private lemma den_pack {u : RowZ} (hu : u ≠ 0) (j : Fin 7) (z : ℍ) :
    den (pack u j) z ≠ 0 :=
  den_ne z (norm_pos_iff.mp ((norm_pack u j).trans_lt' (norm_pos_iff.mpr hu)))

private def nib (u : RowZ) (z : ℍ) : ℂ := (z:ℂ) / den (pack u 3) z

private lemma nib_bound {u : RowZ} (hu : u ≠ 0) (z : ℍ) :
    ‖nib u z‖ ≤ U z ^ 3 / M u := by
  rw [nib,norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (den_pack hu _ z)) (M_pos u)]
  nth_rw 1 [M_eq hu]
  have h := (norm_pack u 3).trans (norm_le_den _ z)
  rw [show U z ^ 3 = U z * U z ^ 2 by ring, mul_assoc]
  exact mul_le_mul (norm_le_U z) h (norm_nonneg _) (U_pos z).le

private lemma K_pack {u : RowZ} (hu : u ≠ 0) (j : Fin 7) (z : ℍ) (s : ℂ) :
    K (pack u j) s z =
    tailFrac (s, off j * nib u z) * K (pack u 3) s z := by
  set b := 1 + off j * nib u z
  have h₀ := den_pack hu 3 z
  have e : den (pack u j) z = b * den (pack u 3) z := by
    unfold b
    rw [nib, add_mul, mul_assoc, div_mul_cancel₀ _ h₀]
    simp only [den, pack_zero, pack_one, show off 3 = 0 by decide, add_zero]
    push_cast
    ring
  have hb : b ≠ 0 := left_ne_zero_of_mul (e ▸ den_pack hu j z)
  have e' : (pitch (pack u j) z : ℂ) =
      -2 * (Real.log ‖b‖:ℂ) + pitch (pack u 3) z := by
    rw [pitch,pitch,e,norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hb)
      (norm_ne_zero_iff.mpr h₀)]
    push_cast
    ring
  rw [K,K,e',e, mul_add, Complex.exp_add, mul_div_mul_comm]
  rfl

def centered (P : Palette) (u : RowZ) (s : ℂ) (z : ℍ) : ℂ :=
  ∑ j, P.ink j * K (pack u j) s z

private lemma gain (P : Palette) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ sound, ∀ z : ℍ, ∀ u : RowZ,
      ‖centered P u s z‖ ≤ C * U z ^ 53 * tax u := by
  obtain ⟨c,hc,he⟩ := frac_estimate P
  let C := max c (7*6^2)
  have hc' : c ≤ C := le_max_left _ _
  have hC := hc.trans hc'
  refine ⟨C,hC,fun s hs z u => ?_⟩
  have hU := U_pos z
  have hM := M_pos u
  let x := U z ^ 3 / M u
  have hx : 0 ≤ x := by unfold x; positivity
  let A := U z ^ 47 * M u ^ (-(1/2):ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hK (j) : ‖K (pack u j) s z‖ ≤ A :=
    K_height hs _ _ (by linarith [hs.1]) (one_le_M u) (M_pack ..)
  have htax : tax u = ((M u)^2)⁻¹ * (M u)^(-(1/2):ℝ) := by
    rw [tax, show -(5/2:ℝ) = -2 + -(1/2) by norm_num, Real.rpow_add hM,
      Real.rpow_neg hM.le, Real.rpow_two]
  rw [show C * U z ^ 53 * tax u = C * x ^ 2 * A from by unfold x A; rw [htax]; ring]
  by_cases hx' : x ≤ 1/6
  · have hu : u ≠ 0 := by
      intro h
      have h1 : 1 ≤ x := by
        simpa [x,h,M] using one_le_pow₀ (one_le_U z) (n := 3)
      linarith
    have hw := nib_bound hu z
    have e : centered P u s z =
        (∑ j, P.ink j * tailFrac (s, off j * nib u z)) * K (pack u 3) s z := by
      rw [centered, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [K_pack hu j z s, mul_assoc]
    rw [e,norm_mul]
    refine mul_le_mul ((he s hs _ (hw.trans hx')).trans ?_) (hK _) (norm_nonneg _) (by positivity)
    exact mul_le_mul hc' (pow_le_pow_left₀ (norm_nonneg _) hw _) (sq_nonneg _) hC
  · have hf : 7 ≤ C * x^2 := by
      calc
        _ = (7 * 6^2) * (1/6:ℝ)^2 := by norm_num
        _ ≤ _ := mul_le_mul (le_max_right _ _)
          (pow_le_pow_left₀ (by norm_num) (le_of_not_ge hx') _) (sq_nonneg _) hC
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf hA)
    rw [centered]
    have h j : ‖P.ink j * K (pack u j) s z‖ ≤ A := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (P.size j)).trans (hK j)
    simpa using (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => h j)

/-! ## The summed series -/

def central (P : Palette) (s : ℂ) (z : ℍ) : ℂ := ∑' u, centered P u s z

variable (P : Palette)

lemma central_sum {s : ℂ} (hs : s ∈ sound) (z : ℍ) :
    HasSum (fun u => centered P u s z) (central P s z) := by
  obtain ⟨C,_,hb⟩ := gain P
  exact ((sum_tax.mul_left _).of_norm_bounded (hb s hs z)).hasSum

open Complex in
lemma central_analytic (z : ℍ) :
    AnalyticOnNhd ℂ (fun s => central P s z) sound := by
  obtain ⟨C,_,hb⟩ := gain P
  have hd (u) : DifferentiableOn ℂ (fun s => centered P u s z) sound := by
    unfold centered
    exact DifferentiableOn.fun_sum fun _ _ _ _ =>
      (analyticAt_const.mul (K_analytic _ _)).differentiableAt.differentiableWithinAt
  exact (differentiableOn_tsum_of_summable_norm (sum_tax.mul_left _) hd sound_open
    (fun u s hs => hb s hs z u)).analyticOnNhd sound_open

lemma central_cont {s : ℂ} (hs : s ∈ sound) : Continuous (central P s) := by
  obtain ⟨C,_,hb⟩ := gain P
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let v x := C * U x ^ 53
  have hc : Continuous v := continuous_const.mul (U_cont.pow 53)
  let S := {x | v x < v z + 1}
  have hv : S ∈ 𝓝 z := hc.continuousAt (gt_mem_nhds (by linarith))
  suffices ContinuousOn (central P s) S by exact this.continuousAt hv
  refine continuousOn_tsum (fun u => ?_) (sum_tax.mul_left (v z + 1)) (fun u x hx => ?_)
  · exact (continuous_finsetSum _ fun _ _ => continuous_const.mul (K_cont _)).continuousOn
  · exact (hb s hs x u).trans (mul_le_mul_of_nonneg_right (le_of_lt hx) (tax_pos u).le)

lemma central_soft : Soft (fun s : sound => central P s.val) := by
  refine ⟨fun s => central_cont P s.property, ?_⟩
  obtain ⟨C,_,hb⟩ := gain P
  have hp := ((Poly.const _ C).mul (U_poly.pow 53)).mul (Poly.const _ (∑' u, tax u))
  refine (hp.comp (fun w : sound × ℍ => w.2)).of_le' (fun ⟨s,z⟩ => ?_)
  simp only [abs_norm]
  exact (central_sum P s.property z).norm_le_of_bounded (sum_tax.hasSum.mul_left _)
    (hb s.val s.property z)

end Center

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
