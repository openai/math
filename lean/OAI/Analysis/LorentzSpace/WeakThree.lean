module

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Weak L³ and Lorentz sizes
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped ENNReal

namespace LorentzSpace
open scoped FastVector

/-- Level bound for weak L³ size at most K. -/
structure WeakThree (f : R3 → R3) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  tail : ∀ t : ℝ, 0 < t → volume {x | t < ‖f x‖} ≤ ENNReal.ofReal ((K / t) ^ 3)

namespace Lorentz

/-- Level size: weak L³ would take a supremum of these. -/
def level (f : R3 → R3) (A : Set R3) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal t * volume {x | x ∈ A ∧ t < ‖f x‖} ^ (1 / 3 : ℝ)

/-- L^{3,q} quasi-norm to the power q, by the level integral. -/
def mass (f : R3 → R3) (A : Set R3) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, (level f A t ^ q) / ENNReal.ofReal t

end Lorentz

variable {f g : R3 → R3} {K L : ℝ}

namespace WeakThree

theorem mono (h : WeakThree f K) (hle : K ≤ L) : WeakThree f L := by
  have := h.nonneg
  exact ⟨this.trans hle, fun t ht => (h.tail t ht).trans (by gcongr)⟩

theorem dominated (h : WeakThree f K) (hgf : ∀ᵐ x ∂volume, ‖g x‖ ≤ ‖f x‖) :
    WeakThree g K :=
  ⟨h.nonneg, fun t ht =>
    le_trans (measure_mono_ae (hgf.mono fun _ hx hy => lt_of_lt_of_le hy hx)) (h.tail t ht)⟩

theorem congr (h : WeakThree f K) (hfg : f =ᵐ[volume] g) : WeakThree g K :=
  h.dominated (hfg.mono fun _ hx => le_of_eq (congrArg _ hx.symm))

theorem sub (h : WeakThree f K) (h' : WeakThree g L) :
    WeakThree (f - g) (2 * (K + L)) := by
  have hK := h.nonneg
  have hL := h'.nonneg
  refine ⟨by positivity, fun t ht => ?_⟩
  have hs : {x | t < ‖(f - g) x‖} ⊆ {x | t / 2 < ‖f x‖} ∪ {x | t / 2 < ‖g x‖} := by
    intro x hx
    rcases lt_or_ge (t / 2) ‖f x‖ with hx' | hx'
    · exact Or.inl hx'
    right
    change t < ‖f x - g x‖ at hx
    show t / 2 < ‖g x‖
    linarith [norm_sub_le (f x) (g x)]
  apply (measure_mono hs).trans
  apply (measure_union_le ..).trans
  apply (add_le_add (h.tail _ (half_pos ht)) (h'.tail _ (half_pos ht))).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show 2 * (K + L) / t = K / (t / 2) + L / (t / 2) by ring]
  exact pow_add_pow_le (by positivity) (by positivity) (by decide)

theorem smul (h : WeakThree f K) {a : ℝ} (ha : 0 < a) :
    WeakThree (fun x => a • f x) (a * K) := by
  refine ⟨mul_nonneg ha.le h.nonneg, fun t ht => ?_⟩
  rw [show a * K / t = K / (t / a) by field_simp]
  apply le_trans _ (h.tail _ (div_pos ht ha))
  apply measure_mono
  intro x hx
  simpa only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    div_lt_iff₀' ha] using hx

theorem zoom (h : WeakThree f K) {r : ℝ} (hr : 0 < r) (z : R3) :
    WeakThree (fun x => r • f (z + r • x)) K := by
  refine ⟨h.nonneg, fun t ht => ?_⟩
  change volume ((fun x => r • x) ⁻¹' ((z + ·) ⁻¹' {y | t < ‖r • f y‖})) ≤ _
  rw [Measure.addHaar_preimage_smul _ hr.ne', measure_preimage_add,
      abs_of_pos (by positivity), show Module.finrank ℝ R3 = 3 by simp [R3, V]]
  apply (mul_le_mul_right ((h.smul hr).tail t ht) _).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [show (r ^ 3)⁻¹ * (r * K / t) ^ 3 = (K / t) ^ 3 by field_simp]

end WeakThree

namespace Lorentz
open ENNReal (ofReal)

variable {q b : ℝ}

theorem lintegral_pow (hq : 0 < q) (hb : 0 ≤ b) :
    ∫⁻ t in Ioc (0 : ℝ) b, ofReal (t ^ (q - 1)) = ofReal (b ^ q / q) := by
  have h : -1 < q - 1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' h).1,
      ← intervalIntegral.integral_of_le hb, integral_rpow (.inl h),
      sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Real.rpow_nonneg ht.1.le _

theorem split (F : ℝ → ℝ≥0∞) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ t in Ioi a, F t = (∫⁻ t in Ioc a b, F t) + ∫⁻ t in Ioi b, F t := by
  rw [← lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, Ioc_union_Ioi_eq_Ioi hab]

private theorem layer {μ : Measure R3} (hm : AEStronglyMeasurable f μ) (hq : 0 < q) :
    ∫⁻ x, ‖f x‖ₑ ^ q ∂μ =
      ofReal q * ∫⁻ t in Ioi 0, μ {x | t < ‖f x‖} * ofReal (t ^ (q - 1)) := by
  rw [← lintegral_rpow_eq_lintegral_meas_lt_mul μ (Eventually.of_forall fun _ => norm_nonneg _)
        hm.norm.aemeasurable hq]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

theorem level_cube (f : R3 → R3) (A : Set R3) (t : ℝ) :
    level f A t ^ 3 = ofReal t ^ 3 * volume {x | x ∈ A ∧ t < ‖f x‖} := by
  rw [level, mul_pow, ← ENNReal.rpow_mul_natCast]
  norm_num

/-- With exponent three the level expression gives the ordinary L³ norm
cubed (with a factor of three). -/
theorem mass_three (hm : AEStronglyMeasurable f volume) {A : Set R3} (hA : MeasurableSet A) :
    ∫⁻ x in A, ‖f x‖ₑ ^ 3 = 3 * mass f A 3 := by
  have h := layer (hm.restrict (s := A)) (q := 3) (by norm_num)
  norm_num at h
  rw [h, mass]
  refine congrArg (3 * ·) (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  change 0 < t at ht
  rw [ENNReal.rpow_ofNat, level_cube, Measure.restrict_apply' hA, inter_comm,
      ENNReal.ofReal_pow ht.le]
  rw [pow_succ' _ 2, mul_assoc,
      mul_div_assoc, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
      mul_comm (_ ^ 2)]
  rfl

end Lorentz

namespace WeakThree
open ENNReal (ofReal)

private theorem kernel (h : WeakThree f K) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    volume {x | t < ‖f x‖} * ofReal (t ^ (p - 1)) ≤
      ofReal (K ^ 3) * ofReal (t ^ (p - 3 - 1)) := by
  apply (mul_le_mul_left (h.tail t ht) _).trans
  have := h.nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show p - 1 = 3 + (p - 3 - 1) from by ring, Real.rpow_add ht, Real.rpow_ofNat,
      ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ ht.ne']

/-- Higher moment estimate under a speed bound. -/
theorem low (h : WeakThree f K) (hm : AEStronglyMeasurable f volume) {p b : ℝ}
    (hp : 3 < p) (hb : 0 ≤ b) (hlo : ∀ᵐ x ∂volume, ‖f x‖ ≤ b) :
    ∫⁻ x, ‖f x‖ₑ ^ p ≤ ofReal (p / (p - 3) * K ^ 3 * b ^ (p - 3)) := by
  have hp' : 0 < p := by linarith
  rw [Lorentz.layer hm hp', Lorentz.split _ hb]
  have hz (t : ℝ) (ht : b < t) :
      volume {x | t < ‖f x‖} * ofReal (t ^ (p - 1)) = 0 := by
    apply mul_eq_zero_of_left
    rw [← compl_compl {x | t < ‖f x‖}]
    exact hlo.mono fun x hx => not_lt.mpr (hx.trans ht.le)
  rw [setLIntegral_congr_fun measurableSet_Ioi hz, lintegral_zero, add_zero]
  apply (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc
    (fun t ht => h.kernel ht.1 p)) _).trans
  have := h.nonneg
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Lorentz.lintegral_pow (sub_pos.mpr hp) hb,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

private theorem tail_integral (b : ℝ) (hb : 0 < b) :
    ∫⁻ t in Ioi b, ofReal (t ^ (2 - 3 - 1 : ℝ)) = ofReal b⁻¹ := by
  have h : (2 - 3 - 1 : ℝ) < -1 := by norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt h hb),
      integral_Ioi_rpow_of_lt h hb,
      show (2 - 3 - 1 + 1 : ℝ) = -1 from by norm_num, Real.rpow_neg_one]
  · simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Real.rpow_nonneg (le_of_lt (hb.trans ht)) _

/-- Energy on finite-volume sets, splitting at speed b. -/
theorem energy (h : WeakThree f K) (hm : AEStronglyMeasurable f volume) (A : Set R3)
    {b : ℝ} (hb : 0 < b) :
    ∫⁻ x in A, ‖f x‖ₑ ^ 2 ≤ ofReal (b ^ 2) * volume A + ofReal (2 * K ^ 3 / b) := by
  have hl := Lorentz.layer (hm.restrict (s := A)) (q := 2) (by norm_num)
  simp only [ENNReal.rpow_ofNat] at hl
  rw [hl, Lorentz.split _ hb.le, mul_add]
  apply add_le_add
  · have hμ (S : Set R3) : (volume.restrict A) S ≤ volume A :=
      (measure_mono (subset_univ S)).trans (Measure.restrict_apply_univ A).le
    apply (mul_le_mul_right (lintegral_mono (fun _ => mul_le_mul_left (hμ _) _)) _).trans
    rw [lintegral_const_mul _ (by fun_prop), Lorentz.lintegral_pow (by norm_num) hb.le,
        mul_comm (volume A), ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), Real.rpow_ofNat,
        show 2 * (b ^ 2 / 2) = b ^ 2 by ring]
  · have hT (t : ℝ) (ht : b < t) :
        (volume.restrict A) {x | t < ‖f x‖} * ofReal (t ^ (2 - 1 : ℝ)) ≤
          ofReal (K ^ 3) * ofReal (t ^ (2 - 3 - 1 : ℝ)) :=
      (mul_le_mul_left (Measure.restrict_apply_le ..) _).trans (h.kernel (hb.trans ht) _)
    apply (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hT) _).trans
    have := h.nonneg
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, tail_integral b hb,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
        ← mul_assoc, ← div_eq_mul_inv]

theorem high (h : WeakThree f K) (hm : AEStronglyMeasurable f volume) {b : ℝ} (hb : 0 < b) :
    ∫⁻ x in {x | b < ‖f x‖}, ‖f x‖ₑ ^ 2 ≤ ofReal (3 * K ^ 3 / b) := by
  apply (h.energy hm _ hb).trans
  apply (add_le_add (mul_le_mul_right (h.tail b hb) _) le_rfl).trans
  have := h.nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      show b ^ 2 * (K / b) ^ 3 + 2 * K ^ 3 / b = 3 * K ^ 3 / b by field_simp; ring]

open scoped Topology in
theorem ae_limit {u : ℕ → R3 → R3} (hu : ∀ᶠ n in atTop, WeakThree (u n) K)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : WeakThree f K := by
  obtain ⟨_, hn⟩ := hu.exists
  refine ⟨hn.nonneg, fun t ht => ?_⟩
  let s (n : ℕ) := {x | ∀ m ≥ n, t < ‖u m x‖}
  have hm : Monotone s := fun _ _ h _ hx _ hk => hx _ (h.trans hk)
  calc volume {x | t < ‖f x‖}
      ≤ volume (⋃ n, s n) := by
        apply measure_mono_ae
        filter_upwards [hl] with x hx ht'
        exact mem_iUnion.mpr (eventually_atTop.mp (hx.norm.eventually (lt_mem_nhds ht')))
    _ = _ := hm.measure_iUnion
    _ ≤ _ := iSup_le fun n => by
        obtain ⟨m, hm', hnm⟩ := (hu.and (eventually_ge_atTop n)).exists
        exact le_trans (measure_mono (fun _ hx => hx _ hnm)) (hm'.tail t ht)

end WeakThree

end LorentzSpace

end

end OAI.Analysis
