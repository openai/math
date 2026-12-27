module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Sparse
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


namespace Interpolation

open Filter Topology

/-- A potential interpolation node. -/
def iy (t : ℝ) : ℂ := Complex.I * t

@[simp] lemma iy_re (t : ℝ) : (iy t).re = 0 := by simp [iy]
@[simp] lemma iy_im (t : ℝ) : (iy t).im = t := by simp [iy]
@[simp] lemma iy_zero : iy 0 = 0 := by simp [iy]
@[simp] lemma iy_neg (t : ℝ) : iy (-t) = -iy t := by simp [iy]
lemma dist_iy (s t : ℝ) : dist (iy s) (iy t) = |s-t| := by simp [dist_eq_norm, iy, ← mul_sub, ← Complex.ofReal_sub]

def pitch (b : ℝ) : ℝ := 4 * (b + 1)

def poleCost (b : ℝ) : ℝ := 2 * pitch b ^ 2

def post (b y : ℝ) : ℂ := pitch b/2 + iy y

def phase (b y : ℝ) : ℂ := if y = 0 then 1 else -(post b (-y)) / post b y

def denominator (b y : ℝ) (z : ℂ) : ℂ := z - iy y + pitch b

def unitPart (b y : ℝ) (z : ℂ) : ℂ := phase b y / denominator b y z

def factor (b y : ℝ) (z : ℂ) : ℂ := (z - iy y) * unitPart b y z

def blaschke (m : ℝ → ℕ) (b : ℝ) (z : ℂ) : ℂ :=
  ∏' y, factor b y z ^ m y

open Complex

variable {b : ℝ} {z : ℂ}

section Factor

variable (hb : 0 ≤ b)
include hb

lemma pitch_ge : 4 ≤ pitch b := by unfold pitch; linarith

lemma poleCost_pos : 0 < poleCost b := by unfold poleCost pitch; positivity

lemma post_ge (y : ℝ) : W y ≤ 2 * ‖post b y‖ := by
  have hr := re_le_norm (post b y)
  have hi := abs_im_le_norm (post b y)
  simp [post] at *
  unfold W
  linarith [pitch_ge hb]

lemma post_ne (y : ℝ) : post b y ≠ 0 :=
  norm_pos_iff.mp (by linarith [W_pos y, post_ge hb y])

lemma norm_phase (y : ℝ) : ‖phase b y‖ = 1 := by
  have he : post b (-y) = (starRingEnd ℂ) (post b y) := by simp [post, iy, map_ofNat]
  unfold phase
  split
  · exact norm_one
  · rw [he, norm_div, norm_neg, norm_conj, div_self (norm_ne_zero_iff.mpr (post_ne hb y))]

variable (hz : |z.re| ≤ b + 2)
include hz

lemma denominator_ge (y : ℝ) : W (z.im - y) ≤ 2 * ‖denominator b y z‖ := by
  have hr := re_le_norm (denominator b y z)
  have hi := abs_im_le_norm (denominator b y z)
  simp [denominator, pitch, W] at *
  linarith [(abs_le.mp hz).1]

lemma den_one (y : ℝ) : 1 ≤ ‖denominator b y z‖ := by
  have := denominator_ge hb hz y
  unfold W at this
  linarith [abs_nonneg (z.im-y)]

lemma denominator_ne (y : ℝ) : denominator b y z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (den_one hb hz y))

omit hb hz in
lemma denominator_sq (y : ℝ) : ‖denominator b y z‖^2 =
    ‖z - iy y‖^2 + pitch b * (pitch b + 2*z.re) := by
  simp [denominator, Complex.sq_norm, normSq_apply]; ring

lemma unitPart_analytic (y : ℝ) : AnalyticAt ℂ (unitPart b y) z :=
  analyticAt_const.div ((analyticAt_id.sub analyticAt_const).add analyticAt_const)
    (denominator_ne hb hz y)

lemma unitPart_ne (y : ℝ) : unitPart b y z ≠ 0 :=
  div_ne_zero (norm_ne_zero_iff.mp (by rw [norm_phase hb]; norm_num)) (denominator_ne hb hz y)

lemma norm_unitPart_le (y : ℝ) : ‖unitPart b y z‖ ≤ 1 := by
  rw [unitPart, norm_div, norm_phase hb]
  exact one_div_le_one_div_of_le zero_lt_one (den_one hb hz y) |>.trans (by simp)

lemma factor_analytic (y : ℝ) : AnalyticAt ℂ (factor b y) z :=
  (analyticAt_id.sub analyticAt_const).mul (unitPart_analytic hb hz y)

omit hz in
lemma norm_factor (y : ℝ) : ‖factor b y z‖ = ‖z - iy y‖ / ‖denominator b y z‖ := by
  rw [factor, unitPart, norm_mul, norm_div, norm_phase hb, mul_one_div]

lemma norm_factor_le (y : ℝ) : ‖factor b y z‖ ≤ 1 := by
  rw [norm_factor hb, div_le_one (norm_pos_iff.mpr (denominator_ne hb hz y)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), denominator_sq]
  exact le_add_of_nonneg_right (mul_nonneg (by unfold pitch; positivity)
    (by unfold pitch; linarith [(abs_le.mp hz).1]))

lemma factor_ne {y : ℝ} (hy : z ≠ iy y) : factor b y z ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hy) (unitPart_ne hb hz y)

def phaseCost (b N : ℝ) := 8 + pitch b * (N + pitch b) * (4 * N)

lemma factor_sub_one {N : ℝ} (hN : 2 + ‖z‖ ≤ N) (y : ℝ) :
    ‖factor b y z - 1‖ ≤ phaseCost b N / W (0-y) ^ 2 := by
  have hn : 0 < N := by linarith [norm_nonneg z]
  have hp : 0 < pitch b := by unfold pitch; positivity
  by_cases hy : y = 0
  · refine (norm_sub_le ..).trans ?_
    subst y
    have h : 8 ≤ phaseCost b N := le_add_of_nonneg_right (by positivity)
    norm_num [W]
    linarith [norm_factor_le hb hz 0]
  have hw : W (0-y)^2 ≤ 4 * N * (‖post b y‖ * ‖denominator b y z‖) := by
    rw [sq, show 4 * N * _ = (2 * ‖post b y‖) * (N * (2 * ‖denominator b y z‖)) by ring]
    refine mul_le_mul (by simpa [W] using post_ge hb y) ?_ (W_pos _).le (by positivity)
    rw [show 0 - y = -z.im + (z.im - y) by ring]
    refine (W_add ..).trans (mul_le_mul ?_ (denominator_ge hb hz y) (W_pos _).le hn.le)
    unfold W
    rw [abs_neg]
    linarith [abs_im_le_norm z]
  have hu : ‖z + pitch b/2‖ ≤ N + pitch b := by
    refine (norm_add_le ..).trans ?_
    rw [norm_div, norm_real, Real.norm_of_nonneg hp.le]
    norm_num
    linarith
  have he : factor b y z - 1 = -(pitch b * (z + pitch b/2)) /
      (post b y * denominator b y z) := by
    rw [factor, unitPart, phase, _root_.ite_eq_right hy]
    field_simp [post_ne hb, denominator_ne hb hz]
    unfold post denominator
    rw [iy_neg]
    ring
  rw [he, norm_div, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hp.le, norm_mul,
    div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr (post_ne hb y))
      (norm_pos_iff.mpr (denominator_ne hb hz y))) (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu hp.le) hw (sq_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

lemma factor_inv_le {y : ℝ} (hy : z ≠ iy y) :
    ‖factor b y z‖⁻¹ ≤ 1 + poleCost b / ‖z - iy y‖ ^ 2 := by
  refine (le_self_pow₀ (one_le_inv₀ (norm_pos_iff.mpr (factor_ne hb hz hy)) |>.mpr
    (norm_factor_le hb hz y)) (by decide : 2 ≠ 0)).trans ?_
  have h := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy)) 2
  rw [norm_factor hb, inv_div, div_pow, div_le_iff₀ h, denominator_sq, add_mul, one_mul,
    div_mul_cancel₀ _ h.ne', add_le_add_iff_left, poleCost, sq,
    mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by unfold pitch; linarith [(abs_le.mp hz).2])
    (by unfold pitch; positivity)

lemma factor_pow_sub_one {N : ℝ} (ht : 2 + ‖z‖ ≤ N) (y : ℝ) (n : ℕ) :
    ‖factor b y z ^ n - 1‖ ≤ phaseCost b N * (n / W (0-y) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    set u := factor b y z
    rw [show u^n * u - 1 = (u^n - 1)*u + (u-1) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, Nat.cast_succ]
    exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (norm_factor_le hb hz y)).trans ih)
      (factor_sub_one hb hz ht y)).trans_eq (by ring)

end Factor

namespace Blaschke

variable {m : ℝ → ℕ} {D : ℝ} (hm : LogSparse m D) (hb : 0 ≤ b)
include hm hb

section

variable (hz : |z.re| ≤ b + 2)
include hz

lemma summable : Summable (fun y => ‖factor b y z ^ m y - 1‖) :=
  ((hm.summable_kernel 0).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun y => factor_pow_sub_one hb hz le_rfl y (m y))

lemma multipliable : Multipliable (fun y => factor b y z ^ m y) := by
  simpa using multipliable_one_add_of_summable (summable hm hb hz)

lemma hasProd : HasProd (fun y => factor b y z ^ m y) (blaschke m b z) :=
  (multipliable hm hb hz).hasProd

lemma ne_zero (h : ∀ y, m y ≠ 0 → z ≠ iy y) : blaschke m b z ≠ 0 := by
  simpa [blaschke] using tprod_one_add_ne_zero_of_summable (fun y => by
    rw [add_sub_cancel]
    by_cases hy : m y = 0
    · simp [hy]
    · exact pow_ne_zero _ (factor_ne hb hz (h y hy))) (summable hm hb hz)

lemma norm_le : ‖blaschke m b z‖ ≤ 1 := by
  refine le_of_tendsto' (hasProd hm hb hz).norm ?_
  intro s
  dsimp
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun y _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_factor_le hb hz y))

end

lemma analytic (hz : |z.re| < b + 2) : AnalyticAt ℂ (blaschke m b) z := by
  let S := {w : ℂ | |w.re| < b + 2} ∩ {w : ℂ | 2 + ‖w‖ < 3 + ‖z‖}
  have ho : IsOpen S := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hzS : z ∈ S := ⟨hz, show 2 + ‖z‖ < _ by linarith⟩
  have ha (y) : DifferentiableOn ℂ (fun w => factor b y w ^ m y) S :=
    fun _ hw => ((factor_analytic hb hw.1.le y).pow _).differentiableAt.differentiableWithinAt
  have hu : HasProdLocallyUniformlyOn (fun y w => factor b y w ^ m y) (blaschke m b) S := by
    unfold blaschke
    simpa using ((hm.summable_kernel 0).mul_left (phaseCost b (3 + ‖z‖)))
      |>.hasProdLocallyUniformlyOn_one_add (f := fun y w => factor b y w ^ m y - 1) ho
        (.of_forall fun y _ hw => factor_pow_sub_one hb hw.1.le hw.2.le y (m y))
        (fun y => (ha y).continuousOn.sub continuousOn_const)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hu
  exact (hu.differentiableOn
    (.of_forall (fun s => .fun_finsetProd (fun y _ => ha y))) ho).analyticAt (ho.mem_nhds hzS)

def omitAt (m : ℝ → ℕ) (y : ℝ) (x : ℝ) : ℕ := if x = y then 0 else m x

omit hb in
lemma sparse_omitAt (y : ℝ) : LogSparse (omitAt m y) D :=
  hm.mono (fun x => by unfold omitAt; split <;> simp)

lemma split (hz : |z.re| ≤ b+2) (y : ℝ) :
    blaschke m b z = factor b y z ^ m y * blaschke (omitAt m y) b z := by
  unfold blaschke
  rw [Multipliable.tprod_eq_mul_tprod_ite' y]
  · congr 1
    refine tprod_congr fun x => ?_
    unfold omitAt
    split <;> simp
  · exact (multipliable (sparse_omitAt hm y) hb hz).congr (fun x => by
      rw [Function.update_apply]
      unfold omitAt
      split <;> simp_all)

lemma omit_ne_zero (y : ℝ) : blaschke (omitAt m y) b (iy y) ≠ 0 := by
  refine ne_zero (sparse_omitAt hm y) hb (by rw [iy_re, abs_zero]; positivity)
    fun t ht he => ht ?_
  have : t = y := by simpa using congrArg im he.symm
  simp [omitAt, this]

lemma peel (hz : |z.re| ≤ b+2) (y : ℝ) :
    blaschke m b z =
      (z - iy y) ^ m y * (blaschke (omitAt m y) b z * unitPart b y z ^ m y) := by
  rw [split hm hb hz y, factor, mul_pow, mul_assoc, mul_comm (_ ^ _) (blaschke ..)]

lemma order (y : ℝ) : analyticOrderAt (blaschke m b) (iy y) = m y := by
  have hy : |(iy y).re| < b+2 := by rw [iy_re, abs_zero]; positivity
  refine (analytic hm hb hy).analyticOrderAt_eq_natCast.mpr
    ⟨_, (analytic (sparse_omitAt hm y) hb hy).mul ((unitPart_analytic hb hy.le y).pow (m y)),
      mul_ne_zero (omit_ne_zero hm hb y) (pow_ne_zero _ (unitPart_ne hb hy.le y)), ?_⟩
  filter_upwards [continuous_re.abs.continuousAt.eventually (gt_mem_nhds hy)]
    with w hw using peel hm hb (le_of_lt hw) y

lemma zero {y : ℝ} (hy : m y ≠ 0) : blaschke m b (iy y) = 0 := by
  rw [split hm hb (by rw [iy_re, abs_zero]; positivity) y]
  simp [factor,hy]

end Blaschke
end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
