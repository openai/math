module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Note
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur.ChoirBlur
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral

/-!
# Time side of the localization kernel

All normalizations are well defined; the resulting time function has the
support and decay used in the moments argument. Here (and below) we don't
need *full* Schwartz convergence in the rescaled variable; just a few of
the estimates yielding it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open scoped ContDiff

namespace Pitch.Valid
variable {q : Pitch} (hq : q.Valid)
include hq

theorem L_pos : 0 < q.L := lt_of_lt_of_le (by norm_num) hq.L

theorem h_pos : 0 < q.h := div_pos hq.L_pos (by norm_num)

theorem D_pos : 0 < q.D := lt_of_lt_of_le (by norm_num) hq.large

theorem D_le : q.D ≤ q.L := mul_le_of_le_one_left hq.L_pos.le hq.w_le

theorem in_range : q.L ∈ q.range := ⟨le_rfl, by linarith [hq.L]⟩

theorem k_up : (q.k : ℝ) ≤ q.D/10000 := Nat.floor_le (by have := hq.D_pos; positivity)

omit hq in
theorem k_lo : q.D/10000 - 1 < (q.k : ℝ) := Nat.sub_one_lt_floor _

theorem k_ge : 6 ≤ q.k := by
  have : 5 < (q.k : ℝ) := lt_of_le_of_lt (by linarith [hq.large]) k_lo
  exact (by exact_mod_cast this : 5 < q.k)

theorem k_pos : 0 < q.k := lt_of_lt_of_le (by decide) hq.k_ge
theorem k_ratio : 8*(q.k : ℝ) / q.h ≤ q.w / 64 := by
  apply (div_le_iff₀ hq.h_pos).mpr
  have := hq.k_up
  unfold Pitch.D at this
  unfold Pitch.h
  linarith [mul_pos hq.w_pos hq.L_pos]

theorem step_pos : 0 < q.h / (8*q.k) := by
  have := hq.h_pos
  have := hq.k_pos
  positivity

theorem steps : q.k * (q.h / (8*q.k)) = q.h / 8 := by
  have := hq.k_pos
  field_simp

end Pitch.Valid

section

variable (P : Profile) {q : Pitch} (hq : q.Valid) {t : ℝ}

theorem density_smooth : ContDiff ℝ ∞ (density P q) :=
  contDiff_const.mul (P.smooth.comp (contDiff_const.mul contDiff_id))

include hq

private theorem density_zero (ht : q.h/8 < |t|) : density P q t = 0 := by
  have hh := hq.h_pos
  rw [density, P.vanishes _ ?_, mul_zero]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 8/q.h), div_mul_eq_mul_div, lt_div_iff₀ hh]
  linarith
private theorem density_mass : ∫ x, density P q x = 1 := by
  have hh := hq.h_pos
  have r : 0 < 8/q.h := by positivity
  unfold density
  rw [integral_const_mul, Measure.integral_comp_mul_left, P.density, smul_eq_mul,
    abs_of_pos (inv_pos.mpr r), mul_one, mul_inv_cancel₀ r.ne']

theorem core_eq :
    core P q = fun t => q.h * Blur.mean (q.h/2) (density P q) t := by
  ext t
  rw [core, Blur.mean, mul_div_cancel₀ _ (by norm_num), mul_div_cancel₀ _ hq.h_pos.ne']

private theorem core_box (t : ℝ) :
    core P q t = ∫ x in Icc (t + -(q.h/2)) (t + q.h/2), density P q x := by
  rw [core, intervalIntegral.integral_comp_add_left, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [hq.h_pos])]

theorem core_mem (t : ℝ) : core P q t ∈ Icc 0 1 := by
  have i : Integrable (density P q) :=
    (density_smooth P).continuous.integrable_of_hasCompactSupport
      (compact_of_zero (fun _ => density_zero P hq))
  have nn (x) : 0 ≤ density P q x :=
    mul_nonneg (by have := hq.h_pos; positivity) (P.nonneg _)
  rw [core_box P hq]
  exact ⟨integral_nonneg nn, (setIntegral_le_integral i (.of_forall nn)).trans
    (density_mass P hq).le⟩

theorem core_zero (ht : 5*q.h/8 < |t|) : core P q t = 0 := by
  rw [core_eq P hq]
  dsimp only
  rw [Blur.mean_eq (c := 0) (by linarith [hq.h_pos]) ?_, mul_zero]
  intro y hy
  apply density_zero P hq
  rw [abs_sub_comm] at hy
  have : |t| ≤ |t-y| + |y| := by simpa using abs_sub_le t y 0
  linarith

theorem core_one (ht : |t| ≤ 3*q.h/8) : core P q t = 1 := by
  rw [core_box P hq, setIntegral_eq_integral_of_forall_compl_eq_zero, density_mass P hq]
  intro y hy
  apply density_zero P hq
  by_contra! hy'
  rw [abs_le] at ht hy'
  exact hy ⟨by linarith, by linarith⟩

theorem core_smooth : ContDiff ℝ ∞ (core P q) := by
  rw [core_eq P hq]
  exact contDiff_const.mul (Blur.mean_contDiff_infty (density_smooth P))

theorem V_smooth : ContDiff ℝ ∞ (V P q) :=
  Blur.mist_contDiff_infty (core_smooth P hq)

theorem V_even : Function.Even (V P q) := by
  refine Blur.mist_even ?_
  have hd : Function.Even (density P q) := by
    intro t
    simp only [density, mul_neg, P.bump_even _]
  rw [core_eq P hq]
  intro t
  simp only [Blur.mean_even hd t]

theorem V_mem : V P q t ∈ Icc 0 1 := Blur.mist_mem hq.step_pos (core_mem P hq)

theorem V_zero (ht : q.h < |t|) : V P q t = 0 := by
  apply Blur.mist_eq hq.step_pos
  rw [hq.steps]
  intro y hy
  apply core_zero P hq
  rw [abs_sub_comm] at hy
  have : |t| ≤ |t-y| + |y| := by simpa using abs_sub_le t y 0
  linarith [hq.h_pos]

theorem V_one (ht : |t| ≤ q.h/4) : V P q t = 1 := by
  apply Blur.mist_eq hq.step_pos
  rw [hq.steps]
  intro y hy
  apply core_one P hq
  have : |y| ≤ |y-t| + |t| := by simpa using abs_sub_le y t 0
  linarith


/-- We only need one derivative and this modest bound; just move a derivative
onto one uniform factor. -/
theorem V_deriv : |deriv (V P q) t| ≤ q.w := by
  let a := q.h/(8*q.k)
  let f := Blur.mist a (q.k-1) (core P q)
  have fa : Continuous f := (Blur.mist_contDiff_infty (core_smooth P hq)).continuous
  have mem (s) : f s ∈ Icc 0 1 := Blur.mist_mem hq.step_pos (core_mem P hq)
  have eq : V P q = Blur.mean a f :=
    calc
      V P q = Blur.mist a ((q.k-1)+1) (core P q) := by rw [Nat.sub_add_cancel hq.k_pos]; rfl
      _ = Blur.mean a f := Blur.mist_succ
  have ha : 0 < 2*a := mul_pos (by norm_num) hq.step_pos
  rw [eq, (Blur.mean_hasDerivAt fa _).deriv, abs_div, abs_of_pos ha]
  have diff : |f (t+a) - f (t-a)| ≤ 2 := by
    obtain ⟨l,r⟩ := mem (t+a)
    obtain ⟨l',r'⟩ := mem (t-a)
    rw [abs_le]; constructor <;> linarith
  grw [diff]
  rw [div_mul_eq_div_div, div_self (by norm_num : (2:ℝ) ≠ 0), one_div]
  unfold a
  rw [inv_div]
  linarith [hq.k_ratio, hq.w_pos]

theorem raw_smooth : ContDiff ℝ ∞ (raw P q) :=
  (contDiff_const.mul (P.p.smooth'.comp (contDiff_const.mul contDiff_id))).mul (V_smooth P hq)

theorem raw_zero (ht : q.h < |t|) : raw P q t = 0 := by rw [raw, V_zero P hq ht, mul_zero]

theorem raw_energy :
    (∫ t in (-1)..1, P.p t ^ 2) ≤ ∫ t, raw P q t ^ 2 := by
  have integ : Integrable (fun t => raw P q t ^ 2) :=
    ((raw_smooth P hq).continuous.pow 2).integrable_of_hasCompactSupport
      (compact_of_zero (r := q.h) (fun t ht => by simp [raw_zero P hq ht]))
  let b := 1/q.w
  have eb : -b ≤ b := neg_le_self (one_div_pos.mpr hq.w_pos).le
  have small : b ≤ q.h/4 := by
    apply (div_le_iff₀ hq.w_pos).mpr
    have := hq.large
    unfold Pitch.D at this
    unfold Pitch.h
    linarith
  have cancel : q.w*b = 1 := mul_div_cancel₀ 1 hq.w_pos.ne'
  calc
    _ = q.w • (∫ t in -b..b, P.p (q.w*t) ^ 2) := by
      rw [intervalIntegral.smul_integral_comp_mul_left (fun t => P.p t ^ 2), mul_neg, cancel]
    _ = ∫ t in -b..b, raw P q t ^ 2 := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le eb]
      intro t ht
      dsimp only
      rw [raw, V_one P hq ((abs_le.mpr ht).trans small), mul_one, mul_pow,
        Real.sq_sqrt hq.w_pos.le]
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le eb]
      exact setIntegral_le_integral integ (.of_forall (fun _ => sq_nonneg _))

theorem raw_energy_pos : 0 < ∫ t, raw P q t ^ 2 := P.energy_pos.trans_le (raw_energy P hq)

theorem gain_pos : 0 < gain P q := inv_pos.mpr (Real.sqrt_pos.mpr (raw_energy_pos P hq))

theorem psi_unit : ∫ t, psi P q t ^ 2 = 1 := by
  unfold psi
  simp_rw [mul_pow, integral_const_mul]
  rw [gain, inv_pow, Real.sq_sqrt (raw_energy_pos P hq).le,
    inv_mul_cancel₀ (raw_energy_pos P hq).ne']

theorem psi_zero (ht : q.h < |t|) : psi P q t = 0 := by rw [psi, raw_zero P hq ht, mul_zero]

theorem psi_compact : HasCompactSupport (psi P q) := compact_of_zero (fun _ => psi_zero P hq)

theorem psi_smooth : ContDiff ℝ ∞ (psi P q) := contDiff_const.mul (raw_smooth P hq)

theorem psi_continuous : Continuous (psi P q) := (psi_smooth P hq).continuous

theorem psi_integrable : Integrable (psi P q) :=
  (psi_continuous P hq).integrable_of_hasCompactSupport (psi_compact P hq)

theorem psi_even : Function.Even (psi P q) := by
  intro t
  simp only [psi, raw, mul_neg, P.p_even _, V_even P hq _]

end


section estimates

variable (P : Profile)

theorem gain_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → gain P q ≤ C :=
  ⟨_, inv_nonneg.mpr (Real.sqrt_nonneg _), fun _ hq =>
    inv_anti₀ (Real.sqrt_pos.mpr P.energy_pos) (Real.sqrt_le_sqrt (raw_energy P hq))⟩

private theorem prof_decay (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, (1+|t|)^j * |P.p t| ≤ C := by
  have := P.p.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (j, 0)) le_rfl le_rfl
  simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this
  exact ⟨_, (this 0).trans' (by positivity), this⟩

private theorem psi_abs {q : Pitch} (hq : q.Valid) (t : ℝ) :
    |psi P q t| ≤ gain P q * (Real.sqrt q.w * |P.p (q.w*t)|) := by
  have m := V_mem P hq (t := t)
  have hg := gain_pos P hq
  rw [psi, raw, abs_mul, abs_mul, abs_mul, abs_of_pos hg, abs_of_nonneg m.1,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  grw [m.2, mul_one]

theorem psi_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ t, (1+q.w*|t|)^j * |psi P q t| ≤ C * Real.sqrt q.w := by
  obtain ⟨B,hB,hb⟩ := gain_le P
  obtain ⟨C,hC,hc⟩ := prof_decay P j
  refine ⟨B*C, by positivity, fun q hq t => ?_⟩
  have := hc (q.w*t)
  have hw := hq.w_pos
  rw [abs_mul, abs_of_pos hw] at this
  grw [psi_abs P hq, hb hq]
  refine le_trans (b := B * ((1+q.w*|t|)^j * |P.p (q.w*t)|) * Real.sqrt q.w)
    (le_of_eq (by ring)) ?_
  gcongr

theorem psi_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → ∀ t, |psi P q t| ≤ C := by
  obtain ⟨C,hC,hc⟩ := psi_decay P 0
  refine ⟨C,hC,fun q hq t => ?_⟩
  have := hc hq t
  grw [hq.w_le] at this
  simpa using this

theorem psi_L1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      (∫ t, |psi P q t|) ≤ C / Real.sqrt q.w := by
  obtain ⟨B,hB,hb⟩ := gain_le P
  refine ⟨B * ∫ t, |P.p t|, mul_nonneg hB (integral_nonneg (fun _ => abs_nonneg _)), fun q hq => ?_⟩
  have hw := hq.w_pos
  have i : Integrable (fun t => |P.p (q.w*t)|) := P.p.integrable.abs.comp_mul_left' hw.ne'
  refine (integral_mono (psi_integrable P hq).abs
    ((i.const_mul _).const_mul B) (fun t =>
      (psi_abs P hq t).trans (mul_le_mul_of_nonneg_right (hb hq) (by positivity)))).trans ?_
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_mul_left (fun t => |P.p t|),
    smul_eq_mul, abs_of_pos (inv_pos.mpr hw)]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hw.le]
private theorem prof_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv P.p t| ≤ C := by
  have := P.p.le_seminorm' ℝ 0 1
  simp only [pow_zero, iteratedDeriv_one, Real.norm_eq_abs, one_mul] at this
  exact ⟨_, (abs_nonneg _).trans (this 0), this⟩

theorem deriv_psi_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → ∀ t, |deriv (psi P q) t| ≤ C := by
  obtain ⟨B,hB,hb⟩ := gain_le P
  obtain ⟨C,hC,hc⟩ := prof_decay P 0
  obtain ⟨E,hE,he⟩ := prof_deriv P
  simp only [pow_zero, one_mul] at hc
  refine ⟨B*(E+C), by positivity, fun q hq t => ?_⟩
  have hwt : HasDerivAt (fun t => q.w*t) q.w t := by simpa using (hasDerivAt_id' t).const_mul q.w
  have hv := ((V_smooth P hq).differentiable (by simp) t).hasDerivAt
  have hp : HasDerivAt (fun t => P.p (q.w*t)) _ t :=
    (P.p.differentiable _).hasDerivAt.comp _ hwt
  have hh : HasDerivAt (psi P q) _ t :=
    ((hp.const_mul (Real.sqrt q.w)).mul hv).const_mul (gain P q)
  rw [hh.deriv, abs_mul, abs_of_pos (gain_pos P hq)]
  grw [hb hq, abs_add_le]
  simp only [abs_mul, abs_of_pos hq.w_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hw := hq.w_pos
  have m := V_mem P hq (t := t)
  have hv1 : |V P q t| ≤ 1 := by rw [abs_of_nonneg m.1]; exact m.2
  have hv2 := (V_deriv P hq (t := t)).trans hq.w_le
  have hw' := hq.w_le
  refine le_trans (b := B * (Real.sqrt 1 * (E * 1) * 1 + Real.sqrt 1 * C * 1)) ?_ (by simp)
  gcongr <;> solve | apply he | apply hc

end estimates

section Overlap

variable (P : Profile) {q : Pitch} (hq : q.Valid)
include hq

theorem psi_support {s u : ℝ} (hu : u ∈ q.range) (hs : psi P q (s-u) ≠ 0) :
    s ∈ Icc (15*q.L/16) (33*q.L/16) := by
  have h : |s-u| ≤ q.h := not_lt.mp (fun ht => hs (psi_zero P hq ht))
  rw [abs_le, Pitch.h] at h
  obtain ⟨ul, ur⟩ := hu
  constructor <;> linarith

theorem psi_shift_cont (u : ℝ) : Continuous (fun s => psi P q (s-u)) :=
  (psi_continuous P hq).comp (continuous_id.sub continuous_const)

theorem psi_shift_compact (u : ℝ) : HasCompactSupport (fun s => psi P q (s-u)) :=
  (psi_compact P hq).comp_homeomorph (Homeomorph.subRight u)

theorem psi_shift_int (u : ℝ) : Integrable (fun s => psi P q (s-u)) :=
  (psi_shift_cont P hq u).integrable_of_hasCompactSupport (psi_shift_compact P hq u)

theorem overlap_int (u v : ℝ) : Integrable (fun s => s * psi P q (s-u) * psi P q (s-v)) :=
  ((continuous_id.mul (psi_shift_cont P hq u)).mul (psi_shift_cont P hq v)
  ).integrable_of_hasCompactSupport (psi_shift_compact P hq v).mul_left

theorem overlap_diag (u : ℝ) : overlap P q u u = u/q.L := by
  have i : Integrable (fun s => s * psi P q s ^ 2) := by
    simpa only [sub_zero, sq, mul_assoc] using overlap_int P hq 0 0
  have o := Measure.integral_comp_mul_left (fun s => s * psi P q s ^ 2) (-1)
  simp only [neg_mul, one_mul, psi_even P hq _, integral_neg, inv_neg, inv_one, abs_neg, abs_one,
    one_smul] at o
  have odd : ∫ s, s * psi P q s ^ 2 = 0 := by linarith
  have j : Integrable (fun s => psi P q s ^ 2) := by
    by_contra h
    have := psi_unit P hq
    rw [integral_undef h] at this
    norm_num at this
  rw [overlap, ← integral_add_right_eq_self _ u]
  simp only [add_sub_cancel_right, mul_assoc, ← sq, add_mul]
  rw [integral_add i (j.const_mul u), odd, integral_const_mul, psi_unit P hq,
    mul_one, zero_add]

omit hq in
private theorem weight_triangle (j : ℕ) {w : ℝ} (hw : 0 ≤ w) (s u v : ℝ) :
    (1+w*|u-v|)^j ≤ 2^j * ((1+w*|s-u|)^j + (1+w*|s-v|)^j) := by
  have ht := abs_sub_le u s v
  rw [abs_sub_comm u s] at ht
  let a := 1+w*|s-u|
  let b := 1+w*|s-v|
  have : 1+w*|u-v| ≤ 2 * max a b := by
    grw [ht]; exact le_trans (b := a+b) (by unfold a b; linarith)
      (by linarith [le_max_left a b, le_max_right a b])
  grw [this]
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_choice a b with h|h <;> rw [h]
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

private theorem overlap_product (j : ℕ) (C : ℝ)
    (hc : ∀ t, (1+q.w*|t|)^j * |psi P q t| ≤ C) (s u v : ℝ) :
    (1+q.w*|u-v|)^j * (|psi P q (s-u)| * |psi P q (s-v)|) ≤
      (2^j*C) * (|psi P q (s-u)| + |psi P q (s-v)|) := by
  grw [weight_triangle j hq.w_pos.le s]
  rw [mul_assoc, add_mul, ← mul_assoc _ |psi P q (s-u)|,
    mul_comm |psi P q (s-u)| |psi P q (s-v)|, ← mul_assoc _ |psi P q (s-v)|]
  grw [hc, hc]
  exact le_of_eq (by ring)

private theorem overlap_bound (j : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ t, (1+q.w*|t|)^j * |psi P q t| ≤ C)
    {u : ℝ} (hu : u ∈ q.range) (v : ℝ) :
    (1+q.w*|u-v|)^j * |overlap P q u v| ≤
      (3 * (2^j*C)) * ((∫ s, |psi P q (s-u)|) + ∫ s, |psi P q (s-v)|) := by
  have iu := (psi_shift_int P hq u).abs
  have iv := (psi_shift_int P hq v).abs
  have hw := hq.w_pos
  rw [overlap, ← integral_div, ← integral_add iu iv, ← integral_const_mul]
  rw [← abs_of_pos (by positivity : 0 < (1+q.w*|u-v|)^j), ← abs_mul,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((iu.add iv).const_mul _) (.of_forall (fun s => ?_))
  rw [show (1+q.w*|u-v|)^j * _ = (s/q.L) * ((1+q.w*|u-v|)^j *
    (psi P q (s-u) * psi P q (s-v))) from ?_,
    Real.norm_eq_abs]
  swap
  · ring
  by_cases hz : psi P q (s-u) = 0
  · rw [hz, zero_mul, mul_zero, mul_zero, abs_zero]
    positivity
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (1+q.w*|u-v|)^j), abs_mul]
  obtain ⟨l,r⟩ := psi_support P hq hu hz
  rw [mul_assoc 3]
  refine mul_le_mul ?_ (overlap_product P hq j C hc s u v) (by positivity) (by norm_num)
  rw [abs_div, abs_of_pos hq.L_pos, div_le_iff₀ hq.L_pos, abs_le]
  constructor <;> linarith [hq.L_pos]

end Overlap

theorem overlap_decay (P : Profile) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → ∀ u ∈ q.range, ∀ v : ℝ,
      |overlap P q u v| ≤ C / (1+q.w*|u-v|)^j := by
  obtain ⟨B,hB,hb⟩ := psi_decay P j
  obtain ⟨C,hC,hc⟩ := psi_L1 P
  refine ⟨3 * (2^j*B) * (C+C), by positivity, fun q hq u hu v => ?_⟩
  have hw := hq.w_pos
  rw [le_div_iff₀' (by positivity)]
  refine (overlap_bound P hq j (by positivity) (hb hq) hu v).trans ?_
  simp_rw [integral_sub_right_eq_self (fun s => |psi P q s|)]
  grw [hc hq]
  rw [← add_div]
  apply le_of_eq
  field_simp

theorem overlap_bounded (P : Profile) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ u ∈ q.range, ∀ v : ℝ, |overlap P q u v| ≤ C := by
  simpa only [pow_zero, div_one] using overlap_decay P 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
