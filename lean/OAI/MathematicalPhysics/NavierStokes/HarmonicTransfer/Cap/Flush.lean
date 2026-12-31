module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Response
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Weight
import OAI.Analysis.AsymptoticField.Comparison
import OAI.Analysis.AsymptoticField.FlatAt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Axial flux for cap

The steady part of the cap will use input flux in three pieces:
* target intensity `roof + lake` for partner self terms,
* fast cosine modes (`riff`) in the cross terms,
* a constant gap contribution (`-roof`).

In the center (`‖z‖ ≤ 1`), the harmonic extension will realize a carefully
prescribed velocity on axis. We estimate the input here, including for
controlling the positive profile through the taper of the line amplitudes.
The taper controls how much of the final gap speed is visible;
the squared-cutoff deficit has *relative* estimates.

## Axial mix

We will prescribe the axial solution through its second derivative:
a positive constant times `(1−cos z)^r`, with zero initial data.
We choose the multiple large to get a convenient positive lower bound
for the resulting axial solution.

The expansion has a positive constant term (which leads to quadratic growth),
plus fast cosines. These modes invite explicit calculation for both harmonic
extension and the pattern to realize the field.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cap.Mix
open Analysis.AsymptoticField Finset
open Set hiding univ range
open scoped FastCol

variable [Scale] {r : ℕ}

def force (r : ℕ) : 𝓡 := (2 * r + 2) * (2 * r + 1) * (cpi ^ 2) ^ r

def spring (r : ℕ) (x : 𝓡) := force r * (2 - 2 * ccos x) ^ r

private theorem one_pi : 1 ≤ cpi := by
  rw [cpi, ← fixed_one, fixed_le]
  exact one_le_two.trans Real.two_le_pi

theorem force_lim (r : ℕ) : force r ≼ₐ 1 :=
  let h := Arch.mul_unit Arch.two (Arch.natCast r)
  (Arch.mul_unit (Arch.mul_unit (Arch.add h Arch.two) (Arch.add h (Arch.refl 1))))
    (Arch.pow_unit (Arch.pow_unit (Arch.fixed_left _) 2) r)

private theorem one_force (r : ℕ) : 1 ≤ force r :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_two.trans (le_add_of_nonneg_left (by positivity)))
    (le_add_of_nonneg_left (by positivity)))
    (one_le_pow₀ (one_le_pow₀ one_pi))

theorem spring_nn (r : ℕ) (x : 𝓡) : 0 ≤ spring r x :=
  mul_nonneg (zero_le_one.trans (one_force r)) (pow_nonneg
    (sub_nonneg.mpr (mul_le_of_le_one_right (by norm_num)
      ((le_abs_self _).trans (abs_ccos_le_one x)))) _)

theorem spring_lower (r : ℕ) {x : 𝓡} (hx : |x| ≤ 1) :
    (2 * r + 2) * (2 * r + 1) * x ^ (2 * r) ≤ spring r x := by
  rw [pow_mul, spring, force, mul_assoc _ ((cpi ^ 2) ^ r), ← mul_pow]
  have h := ccos_le_one_sub_mul_sq (hx.trans one_pi)
  rw [div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ (pow_pos cpi_pos _)] at h
  gcongr
  linarith only [h, sq_nonneg x]

def factor (r i : ℕ) : 𝓡 :=
  force r * ((-1) ^ r * (-1) ^ i) * (2 * r).choose i

private theorem binomial (r : ℕ) (x : 𝓡) :
    spring r x = ∑ i ∈ range (2 * r + 1), factor r i * ccos ((i - (r : 𝓡)) * x) := by
  have e : (spring r x : 𝓒) =
      ∑ i ∈ range (2 * r + 1), factor r i * wave ((i - (r : 𝓡)) * x) := by
    have h : 2 - (2 : 𝓒) * ccos x = -1 * wave (-x) * (-1 * wave x + 1) ^ 2 := by
      rw [ccos, two_cre, star_wave]
      have u : wave x * wave (-x) = 1 := by rw [← wave_add, add_neg_cancel, wave_zero]
      linear_combination (wave x - 2) * u
    rw [spring]
    push_cast [map_ofNat]
    rw [h, mul_pow, mul_pow, ← pow_mul, add_pow, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_pow, one_pow, factor, sub_mul, sub_eq_add_neg,
      ← mul_neg, wave_add, wave_nat_mul, wave_nat_mul]
    push_cast [map_ofNat]
    ring
  simpa [cre_mul, ccos] using congrArg cre e

def mass (r : ℕ) := factor r r

def coeff (j : Fin r) :=
  factor r (r - (j.val + 1)) + factor r (r + (j.val + 1))

def freq (j : Fin r) : 𝓡 := j.val + 1

theorem mass_ge (r : ℕ) : 1 ≤ mass r := by
  rw [mass, factor, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
  exact one_le_mul_of_one_le_of_one_le (one_force _) (Nat.one_le_cast.mpr (Nat.choose_pos (by omega)))

private theorem factor_lim (r i : ℕ) : factor r i ≼ₐ 1 :=
  let h := Arch.neg (Arch.refl 1)
  (Arch.mul_unit (Arch.mul_unit (force_lim r)
    (Arch.mul_unit (Arch.pow_unit h r) (Arch.pow_unit h i)))) (Arch.natCast _)

theorem mass_lim (r : ℕ) : mass r ≼ₐ 1 := factor_lim _ _
theorem coeff_lim (j : Fin r) : coeff j ≼ₐ 1 := Arch.add (factor_lim _ _) (factor_lim _ _)
theorem freq_lim (j : Fin r) : freq j ≼ₐ 1 := Arch.add (Arch.natCast _) (Arch.refl _)
theorem freq_one (j : Fin r) : 1 ≤ freq j := le_add_of_nonneg_left (by positivity)

private theorem symmetric (f : ℕ → 𝓡) (r : ℕ) :
    ∑ i ∈ range (2 * r + 1), f i =
      f r + ∑ j : Fin r, (f (r - (j.val + 1)) + f (r + (j.val + 1))) := by
  rw [show 2 * r + 1 = r + (r + 1) by omega, sum_range_add, sum_range_succ', add_zero,
    ← sum_range_reflect f r, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [Nat.sub_sub, add_comm 1, sum_add_distrib]
  abel

theorem expansion (r : ℕ) (x : 𝓡) :
    spring r x = mass r + ∑ j : Fin r, coeff j * ccos (freq j * x) := by
  rw [binomial, symmetric, sub_self, zero_mul, ccos_zero, mul_one, mass]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rw [Nat.cast_sub (by omega : j.val + 1 ≤ r)]
  push_cast
  rw [add_sub_cancel_left, sub_right_comm, sub_self, zero_sub, neg_mul, ccos_neg,
    ← add_mul, coeff, freq]

/-! ### Double primitive -/

def amount (j : Fin r) := 8 * coeff j * (freq j ^ 2)⁻¹

theorem amount_lim (j : Fin r) : amount j ≼ₐ 1 :=
  let h : (8 : 𝓡) ≼ₐ 1 := by simpa using Arch.natCast 8
  (Arch.mul_unit (Arch.mul_unit h (coeff_lim j)))
    (Arch.inv_unit (Arch.of_le zero_le_one (one_le_pow₀ (freq_one j))))

/-- Central profile on axis. -/
def axis (r : ℕ) (x : 𝓡) :=
  8 * mass r * x ^ 2 + ∑ j : Fin r, 2 * amount j * (1 - ccos (freq j * x))

def prime (r : ℕ) (x : 𝓡) :=
  16 * mass r * x + ∑ j : Fin r, 2 * amount j * (csin (freq j * x) * freq j)

theorem axis_zero (r : ℕ) : axis r 0 = 0 := by simp [axis]
theorem prime_zero (r : ℕ) : prime r 0 = 0 := by simp [prime]

theorem axis_regular (r : ℕ) : Regular (axis r) := by
  unfold Regular axis
  fun_prop

theorem axis_cdat (r : ℕ) (x : 𝓡) : HasRegularDerivAlongAt x 1 (axis r) (prime r x) := by
  refine (.add (.of_eq (.const_mul (.pow .id 2) _) (by ring)) (.sum _ fun j => ?_))
  exact (.const_mul (.of_eq (.sub (.const _) (.ccos (.const_mul .id _))) (by ring)) _)

private theorem prime_regular (r : ℕ) : Regular (prime r) :=
  ((axis_regular r).cd uniqueDiffOn_univ _).congr fun x _ => (axis_cdat r x).eqn.symm

theorem prime_cdat (r : ℕ) (x : 𝓡) : HasRegularDerivAlongAt x 1 (prime r) (16 * spring r x) := by
  rw [expansion, mul_add, mul_sum]
  refine .add (.of_eq (.const_mul .id _) (mul_one _)) (.sum _ fun j => ?_)
  refine .of_eq (.const_mul (.mul_const (.csin (.const_mul .id _)) _) _) ?_
  have h : freq j ≠ 0 := (zero_lt_one.trans_le (freq_one j)).ne'
  rw [amount]
  field_simp
  ring

private theorem lift_lower {f g : 𝓡 → 𝓡} {c : 𝓡} {n : ℕ}
    (hf : Regular f) (hf' : ∀ x, HasRegularDerivAlongAt x 1 f (g x))
    (h0 : f 0 = 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hb : ∀ x ∈ Set.Icc (0 : 𝓡) 1, c * (↑n + 1) * x ^ n ≤ g x)
    (x) (hx : 0 ≤ x) : c * min x 1 ^ (n + 1) ≤ f x := by
  have nn : 0 ≤ min x 1 := le_min hx zero_le_one
  refine le_trans ?_ ((hf.ni.mono (subset_univ _)).le_of_deriv_nonneg
    (min_le_left x 1) (fun y hy => ⟨_, (hf' y).hasDerivAt, hg y (nn.trans hy.1.le)⟩))
  have h := ((hf.ni.sub ((NearlyInternalOn.const c).mul (NearlyInternalOn.id.pow (n + 1)))).mono
    (subset_univ _)).le_of_deriv_nonneg nn
  rw [h0, zero_pow (by omega), mul_zero, sub_zero] at h
  refine sub_nonneg.mp (h fun y hy =>
    ⟨_, ((hf' y).sub (.const_mul (.pow .id _) _)).hasDerivAt, sub_nonneg.mpr ?_⟩)
  simpa [← mul_assoc] using hb y ⟨hy.1.le, hy.2.le.trans (min_le_right _ _)⟩

theorem axis_lower (r : ℕ) (x : 𝓡) :
    16 * min |x| 1 ^ (2 * (r + 1)) ≤ axis r x := by
  have dp (y) (hy : 0 ≤ y) :
      16 * (↑(2 * r + 1 : ℕ) + 1 : 𝓡) * min y 1 ^ (2 * r + 1) ≤ prime r y := by
    refine lift_lower (prime_regular r) (prime_cdat r) (prime_zero r)
      (fun y _ => mul_nonneg (by norm_num) (spring_nn r y)) (fun z hz => ?_) y hy
    push_cast
    calc
      _ = 16 * ((2 * r + 2) * (2 * r + 1) * z ^ (2 * r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (spring_lower r (by rw [abs_of_nonneg hz.1]; exact hz.2)) (by norm_num)
  have even : axis r |x| = axis r x := by rcases abs_choice x with h | h <;> simp [h, axis]
  rw [← even, show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
  refine lift_lower (axis_regular r) (axis_cdat r) (axis_zero r)
    (fun y hy => le_trans (by positivity) (dp y hy)) (fun y hy => ?_) _ (abs_nonneg x)
  simpa only [min_eq_left hy.2] using dp y hy.1

private theorem spring_flat (r) : FlatAt (2 * r) (spring r) 0 := by
  have h : FlatAt 1 (fun z : 𝓡 => 2 * csin (2⁻¹ * z)) 0 :=
    .one (by fun_prop) (by simp)
  refine ((h.pow_one (2 * r)).left_mul (.const (force r))).congr ?_
  filter_upwards with z
  rw [pow_mul, spring]
  congr 2
  have e : ccos z = _ :=
    (congrArg ccos (show z = 2⁻¹ * z + 2⁻¹ * z by ring)).trans (ccos_add ..)
  rw [e]
  linear_combination 2 * csin_sq_add_ccos_sq (2⁻¹ * z)

theorem axis_vanish (r : ℕ) : ∀ j, j < 2 * (r + 1) →
    cds Set.univ (List.replicate j (1 : 𝓡)) (axis r) 0 = 0 := by
  rintro (_ | _ | j) hj
  · exact axis_zero r
  · exact (axis_cdat r 0).eqn.trans (prime_zero r)
  rw [List.replicate_succ', cds_append, cds_singleton, funext (fun z => (axis_cdat r z).eqn),
    List.replicate_succ', cds_append, cds_singleton, funext (fun z => (prime_cdat r z).eqn)]
  exact ((spring_flat r).left_mul (.const _)).van _ (by rw [List.length_replicate]; omega)

end HarmonicTransfer.Cap.Mix

/-! ## The flux -/

namespace HarmonicTransfer.Cap.Kiln
open Analysis.AsymptoticField Set Mix
open scoped FastCol

variable [Scale] {z y : 𝓡} {r : ℕ}

def cut := ccut W

/-- Squared-cutoff deficit. -/
def mark (z : 𝓡) := 1 - cut z ^ 2

/-- Outer speed in base units. -/
def roof := outer / base

def haul (r : ℕ) := ∑ j : Fin r, amount j

def note (j : Fin r) := amount j * (radial 1 (freq j) 0)⁻¹

def riff (r : ℕ) (z : 𝓡) :=
  ∑ j : Fin r, note j * ccos (freq j * z)

def pit (r : ℕ) (z : 𝓡) := (4 * mass r) * (z * cut z) ^ 2

def lake (r : ℕ) (z : 𝓡) := (mass r - haul r) - pit r z

def flush (r : ℕ) (z : 𝓡) :=
  (roof + lake r z) * cut z ^ 2 + riff r z * cut z - roof

/-! ## Taper -/

theorem width : 1 < ‖W‖ := by
  trop

private theorem pos : 0 < W := cpowN_pos _

theorem base_pos : 0 < base := cpowN_pos _

theorem roof_pos : 0 < roof := div_pos (cpowN_pos _) base_pos

theorem room_strict : ‖W‖ ^ 2 < ‖roof‖ := by
  rw [roof]
  trop

private theorem large : 1 ≤ ‖W‖ ^ 2 := one_le_pow₀ width.le

theorem regular_cut : Regular cut := regular_ccut _

theorem cut_jet (z : 𝓡) : JetBound {w | ‖w‖ ≤ ‖W‖} cut z 1 :=
  (cjet_ccut pos z).mono_set fun _ h => le_trans h (le_max_right ‖z‖ ‖W‖)

theorem regular_mark : Regular mark :=
  (RegularOn.const _).sub (regular_cut.pow 2)

theorem cut_core (h : ‖z‖ ≤ 1) : cut z = 1 :=
  ccut_eq_one_of_lt pos (h.trans_lt width)

theorem cut_exterior (h : ‖W‖ < ‖z‖) : cut z = 0 :=
  ccut_eq_zero_of_lt pos h

private theorem central (h : ‖z‖ < ‖W‖) : mark z = 0 := by simp [mark, cut, ccut_eq_one_of_lt pos h]

theorem mark_nn (z : 𝓡) : 0 ≤ mark z :=
  sub_nonneg.mpr (pow_le_one₀ (ccut_nonneg ..) (ccut_le_one ..))

theorem mark_le (z : 𝓡) : ‖mark z‖ ≤ 1 := by
  simpa using norm_mono (mark_nn z) (sub_le_self _ (sq_nonneg _))

private theorem mono_mark (h : |y| ≤ |z|) : ‖mark y‖ ≤ ‖mark z‖ := by
  apply norm_mono (mark_nn y)
  refine sub_le_sub_left (pow_le_pow_left₀ (ccut_nonneg ..) (monotone_cstep ?_) _) _
  rw [div_pow, div_pow]
  have : y ^ 2 ≤ z ^ 2 := sq_le_sq.mpr h
  gcongr

/-- Relative bound by interpolation and monotonicity. -/
theorem mark_jet (z : 𝓡) : JetBound {v | ‖v‖ ≤ ‖W‖} mark z ‖mark z‖ := by
  rcases lt_or_ge ‖z‖ ‖W‖ with h | h
  · refine (JetBound.zero (norm_nonneg _)).congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
    exact central hy
  refine regular_mark.interp isOpen_univ (subset_univ (uIcc 0 z))
    (.of_ordConnected ordConnected_uIcc fun v hv =>
      ⟨0, left_mem_uIcc, z, right_mem_uIcc, by rw [sub_zero]; exact le_trans hv h⟩)
    (fun y _ => (JetBound.const _).sub ((cut_jet y).pow 2))
    (fun y hy => mono_mark (by simpa using abs_sub_left_of_mem_uIcc hy)) z right_mem_uIcc

/-! ## Freezing scale -/

def span (z : 𝓡) := min (max 1 ‖z‖) ‖W‖

/-- Growing speed scale from axial height, before applying
the high order cap rule at small sizes. -/
def scale (z : 𝓡) :=
  max (span z ^ 2) (‖roof‖ * ‖mark z‖)

/-- Error tolerance for unit-ball freezing. -/
def slack (z : 𝓡) := scale z / span z

theorem span_one (z : 𝓡) : 1 ≤ span z := le_min (le_max_left ..) width.le
theorem span_pos (z : 𝓡) : 0 < span z := zero_lt_one.trans_le (span_one z)

theorem scale_small (hz : ‖z‖ ≤ 1) : scale z = 1 := by
  rw [scale, span, central (hz.trans_lt width), max_eq_left hz, min_eq_left width.le]
  simp

theorem scale_one (z : 𝓡) : 1 ≤ scale z :=
  le_max_of_le_left (one_le_pow₀ (span_one z))

theorem scale_le (z : 𝓡) : scale z ≤ ‖roof‖ :=
  max_le ((pow_le_pow_left₀ (span_pos z).le (min_le_right ..) _).trans room_strict.le)
    (mul_le_of_le_one_right (norm_nonneg _) (mark_le z))

theorem scale_mono (h : |y| ≤ |z|) : scale y ≤ scale z := by
  have : ‖y‖ ≤ ‖z‖ := by simpa [norm_abs_eq_norm] using norm_mono (abs_nonneg y) h
  have := mono_mark h
  unfold scale span
  gcongr

theorem one_slack (z : 𝓡) : 1 ≤ slack z :=
  (one_le_div (span_pos z)).mpr
    (le_max_of_le_left (le_self_pow₀ (span_one z) (by decide)))

theorem slack_le (z : 𝓡) : slack z ≤ scale z :=
  div_le_self (zero_le_one.trans (scale_one z)) (span_one z)

theorem slack_strict (hz : 1 < ‖z‖) : slack z < scale z :=
  div_lt_self (zero_lt_one.trans_le (scale_one z)) (lt_min (lt_max_of_lt_right hz) width)

/-! ## Flux estimates -/

theorem regular_riff (r) : Regular (riff r) :=
  RegularOn.sum fun _ _ => (RegularOn.const _).mul (((RegularOn.const _).mul RegularOn.id).ccos)

private theorem regular_pit (r) : Regular (pit r) :=
  (RegularOn.const _).mul ((RegularOn.id.mul regular_cut).pow _)

theorem regular_lake (r) : Regular (lake r) :=
  (RegularOn.const _).sub (regular_pit r)

theorem regular_flush (r) : Regular (flush r) :=
  ((((RegularOn.const _).add (regular_lake r)).mul (regular_cut.pow 2)).add
    ((regular_riff r).mul regular_cut)).sub (RegularOn.const _)

theorem mass_norm (r) : ‖mass r‖ = 1 := by
  simpa using le_antisymm (Arch.norm_le (mass_lim r)) (norm_mono zero_le_one (mass_ge r))

private theorem note_radius (j : Fin r) : 1 ≼ₐ radial 1 (freq j) 0 :=
  Arch.trans (Arch.of_le zero_le_one (radial_ge (freq_lim j) _ zero_core.1))
    (Arch.mul_unit (guard_limited (freq_lim j)) (Arch.refl _))

theorem note_lim (j : Fin r) : note j ≼ₐ 1 :=
  Arch.mul_unit (amount_lim j) (Arch.inv_unit (note_radius j))

theorem note_norm (j : Fin r) : ‖note j‖ ≤ 1 := by simpa using Arch.norm_le (note_lim j)

theorem note_eq (j : Fin r) : note j * radial 1 (freq j) 0 = amount j :=
  inv_mul_cancel_right₀ (Arch.ne_zero (note_radius j)) _

local notation "box(" r ")" => Set.ofPred (fun v : 𝓡 => ‖v‖ ≤ (r))

private theorem reserve (r) {z} {P} :
    JetBound P (fun _ : 𝓡 => mass r - haul r) z 1 :=
  (((JetBound.const _).mono (mass_norm _).le).sub (JetBound.sum zero_le_one
    (fun j _ => (JetBound.const _).mono
      (by simpa using Arch.norm_le (amount_lim j))))).mono (max_self _).le

private theorem riff_jet (r) (z) : JetBound box(1) (riff r) z 1 := by
  refine JetBound.sum zero_le_one fun j _ =>
    ((JetBound.const _).mul ((cjet_ccos _).comp_linear (x := z)
      (freq j • ContinuousLinearMap.id 𝓡 𝓡) ?_)).mono (by simpa using note_norm j)
  intro v hv
  change ‖freq j * v‖ ≤ 1
  rw [norm_mul]
  exact ProductBound.le_one (by simpa using Arch.norm_le (freq_lim j)) (norm_nonneg _) hv

private theorem pit_jet (r) {R : ℝ} (lo : span z ≤ R) (hi : R ≤ ‖W‖) :
    JetBound box(R) (pit r) z (R ^ 2) := by
  rcases le_or_gt ‖z‖ ‖W‖ with h | h
  · have hz : ‖z‖ ≤ R := (le_min (le_max_right ..) h).trans lo
    exact ((JetBound.const _).mul (((JetBound.id_box hz).mul
      ((cut_jet z).mono_set fun _ hv => le_trans hv hi)).pow 2)).mono (by simp [mass_norm])
  refine (JetBound.zero (sq_nonneg R)).congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
  simp [pit, cut_exterior hy]

theorem lake_jet (r) (z) : JetBound box(‖W‖) (lake r) z (‖W‖ ^ 2) :=
  ((reserve r).sub (pit_jet r (min_le_right ..) le_rfl)).mono (max_eq_right large).le

/-! ## Freezing on unit balls

`lead` is chosen so `flush + lead` simplifies to small terms.
It also identifies the growing speed scale. -/

def lead (r : ℕ) (z : 𝓡) := 1 + (pit r z * cut z ^ 2 + roof * mark z)

private theorem regular_lead (r) : Regular (lead r) :=
  (RegularOn.const _).add (((regular_pit r).mul (regular_cut.pow 2)).add
    ((RegularOn.const _).mul regular_mark))

private theorem pit_nn (r) (z) : 0 ≤ pit r z * cut z ^ 2 := by
  have := zero_le_one.trans (mass_ge r)
  unfold pit
  positivity

theorem lead_nn (r) (z) : 0 ≤ lead r z :=
  add_nonneg zero_le_one (add_nonneg (pit_nn ..) (mul_nonneg roof_pos.le (mark_nn _)))

private theorem lead_jet (r) (z) :
    JetBound box(span z) (lead r) z (scale z) := by
  have hi : span z ≤ ‖W‖ := min_le_right ..
  have h : box(span z) ⊆ box(‖W‖) := fun _ hv => le_trans hv hi
  refine ((JetBound.const _).add (((pit_jet r le_rfl hi).mul (((cut_jet z).mono_set h).pow 2)).add
    ((JetBound.const _).mul ((mark_jet z).mono_set h)))).mono ?_
  rw [one_pow, mul_one, norm_one]
  exact max_le (scale_one z) le_rfl

theorem lead_norm (r) (z) : ‖lead r z‖ = scale z := by
  refine le_antisymm (lead_jet r z).norm ?_
  have h := mul_nonneg roof_pos.le (mark_nn z)
  rw [lead, norm_add_of_nonneg zero_le_one (add_nonneg (pit_nn ..) h),
    norm_add_of_nonneg (pit_nn ..) h, norm_mul roof, norm_one]
  rcases (mark_le z).eq_or_lt with e | l
  · rw [e, mul_one]
    exact (scale_le z).trans (le_max_of_le_right (le_max_right ..))
  refine max_le ?_ (le_max_of_le_right (le_max_right ..))
  have c : ‖cut z ^ 2‖ = 1 := um_eq norm_one (by rwa [norm_sub_rev])
  have b : ‖pit r z * cut z ^ 2‖ = ‖z‖ ^ 2 := by
    rw [pit, mul_pow, norm_mul, c, mul_one, norm_mul, norm_mul, mass_norm, norm_mul, c, norm_pow]
    simp
  rw [b]
  refine (pow_le_pow_left₀ (span_pos z).le (min_le_left ..) 2).trans ?_
  rcases max_choice 1 ‖z‖ with e | e
  · rw [e, one_pow]; exact le_max_left ..
  · rw [e]; exact le_max_of_le_right (le_max_left ..)

private theorem stable (h : ‖y - z‖ ≤ 1) :
    span y = span z ∧ scale y = scale z := by
  have e : span y = span z := by
    rcases le_or_gt ‖z‖ 1 with l | l
    · rw [span, span, max_eq_left (um_pass h l), max_eq_left l]
    · rw [span, span, um_eq rfl (h.trans_lt l)]
  refine ⟨e, ?_⟩
  rw [scale, scale, e, Regular.norm_eq_of_cjet regular_mark mark_jet (h.trans_lt width)]

/-- Freeze the negative leading part, paying one derivative. -/
private theorem shift (r) (h : ‖y - z‖ ≤ 1) :
    JetBound box(1) (fun t => lead r t - lead r z) y (slack z) := by
  rw [um_box_eq]
  refine (((regular_lead r).sub (.const _)).mono (subset_univ _)).tune_ball zero_lt_one
    (span_one z) 1 (A := scale z) ?_ ?_ ?_ y (mem_closedBall_iff_norm.mpr h)
  · intro x hx
    obtain ⟨a, b⟩ := stable (mem_closedBall_iff_norm.mp hx)
    rw [← um_box_eq, ← a]
    exact ((lead_jet r x).sub (JetBound.const _)).mono (by rw [lead_norm, b, max_self])
  · rintro (_ | _) len _
    · simpa [cds_nil] using zero_le_one.trans (one_slack z)
    · simp at len
  · rw [pow_one, slack, div_mul_eq_mul_div, one_mul]

theorem freeze (r) (h : ‖y - z‖ ≤ 1) :
    JetBound box(1) (fun t => flush r t + lead r z) y (slack z) := by
  have c : JetBound box(1) cut y 1 := (cut_jet y).mono_set fun _ hv => le_trans hv width.le
  refine (((((JetBound.const (1 : 𝓡)).add ((reserve r).mul (c.pow 2))).add ((riff_jet r y).mul c)).sub
    (shift r h)).mono ?_).congr (Filter.Eventually.of_forall fun t => ?_)
  · simp [one_slack]
  unfold flush lead lake mark
  ring

theorem flush_jet (r) (z) : JetBound box(1) (flush r) z ‖roof‖ :=
  ((((freeze r (show ‖z - z‖ ≤ 1 by simp)).sub (JetBound.const _)).mono
    (by rw [lead_norm, max_eq_right (slack_le z)]; exact scale_le z)).congr
      (Filter.Eventually.of_forall fun _ => (add_sub_cancel_right ..).symm))

end HarmonicTransfer.Cap.Kiln

end

end OAI.MathematicalPhysics.NavierStokes
