module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Rates of displacement measures

At large positive times the mass of a long interval grows like
its length, with bounded error. On the line the slope is
the reciprocal local degree. Negative tails have finite mass.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Set Displacement Guard
open scoped ENNReal

variable {F : Level}

open Level

namespace Displacement

def steps (P a b : ℝ) : Finset ℤ := Finset.Icc ⌈a/P⌉ ⌊b/P⌋

variable {P a b : ℝ}

lemma mem_steps (hP : 0 < P) (k : ℤ) :
    k ∈ steps P a b ↔ (k:ℝ) * P ∈ Icc a b := by
  rw [steps, Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hP, le_div_iff₀ hP]
  rfl

lemma card_steps (hP : 0 < P) (hab : a ≤ b) :
    ((steps P a b).card : ℝ) = ⌊b/P⌋ + 1 - ⌈a/P⌉ := by
  have he : ⌈a/P⌉ ≤ ⌊b/P⌋ + 1 := by
    rw [Int.ceil_le, Int.cast_add, Int.cast_one]
    exact (div_le_div_of_nonneg_right hab hP.le).trans (Int.lt_floor_add_one _).le
  rw [steps, Int.card_Icc]
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr he)

lemma card_steps_err (hP : 0 < P) (hab : a ≤ b) :
    |(steps P a b).card * P - (b-a)| ≤ P := by
  rw [← div_le_one hP, ← abs_of_pos hP, ← abs_div]
  rw [abs_of_pos hP, sub_div, mul_div_cancel_right₀ _ hP.ne', card_steps hP hab, sub_div, abs_le]
  constructor
  · linarith [Int.lt_floor_add_one (b/P), Int.ceil_lt_add_one (a/P)]
  · linarith [Int.floor_le (b/P), Int.le_ceil (a/P)]

lemma card_steps_le (hP : 0 < P) (ha : 0 < a) (hab : a ≤ b) :
    (steps P a b).card * P ≤ b := by
  have hx : 1 ≤ (⌈a/P⌉ : ℤ) := Int.add_one_le_iff.mpr (Int.ceil_pos.mpr (by positivity))
  rw [← le_div_iff₀ hP, card_steps hP hab]
  linarith [Int.floor_le (b/P), show (1 : ℝ) ≤ ⌈a/P⌉ by exact_mod_cast hx]

end Displacement

variable {a b : ℝ}

section Finite

variable (w : FPlace F)

lemma gamma_finite_Icc_eq (ha : 0 < a) :
    gamma F (.finite w) {x | x.t ∈ Icc a b} =
      ENNReal.ofReal ((steps (Real.log w.p) a b).card * Real.log w.p) := by
  rw [gamma_finite_time, tsum_eq_sum (s := steps (Real.log w.p) a b)]
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mem_steps (log_pos w)] at hk
    have hp : 0 < (k:ℝ) := pos_of_mul_pos_left (ha.trans_le hk.1) (log_pos w).le
    rw [indicator_of_mem hk, atomBand_univ w (Int.cast_pos.mp hp).ne',
      min_eq_left (Real.one_le_exp (ha.trans_le hk.1).le), mul_one]
  · exact fun k hk => indicator_of_notMem ((mem_steps (log_pos w) k).not.mp hk) _

lemma gamma_finite_line_Icc_eq (ha : 0 < a) :
    gamma F (.finite w) (F.line (Icc a b)) =
      ENNReal.ofReal ((steps (linePeriod w) a b).card * linePeriod w / w.localDegree) := by
  rw [gamma_finite_line, tsum_eq_sum (s := steps (linePeriod w) a b)]
  · rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mem_steps (linePeriod_pos w)] at hk
    rw [indicator_of_mem, min_eq_left (Real.one_le_exp (ha.trans_le hk.1).le), mul_one]
    · rw [w.localDegree_eq, linePeriod, Nat.cast_mul, mul_comm _ (Real.log _),
        mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (w.inertiaDeg_pos ℚ).ne')]
    · exact ⟨hk, mt mem_singleton_iff.mp (ha.trans_le hk.1).ne'⟩
  · intro k hk
    exact indicator_of_notMem (fun h => hk ((mem_steps (linePeriod_pos w) k).mpr h.1)) _

end Finite

section Infinite

variable (w : IPlace F)

private lemma id_int (ha : 0 < a) : IntegrableOn idDensity (Icc a b) :=
  ContinuousOn.integrableOn_compact isCompact_Icc
    (fun _ hx => (continuousAt_idDensity (ha.trans_le hx.1).ne').continuousWithinAt)

private lemma conj_int : IntegrableOn conjDensity (Icc a b) :=
  continuous_conjDensity.continuousOn.integrableOn_compact isCompact_Icc

lemma gamma_real_infinite_Icc_eq (ha : 0 < a) :
    (gamma F (.infinite w)).real {x | x.t ∈ Icc a b} =
      (∫ t in Icc a b, idDensity t) + ∫ t in Icc a b, conjDensity t := by
  rw [Measure.real, gamma_infinite_apply]
  change ((∫⁻ t in Icc a b, ENNReal.ofReal (idDensity t)) +
    ∫⁻ t in Icc a b, ENNReal.ofReal (conjDensity t)).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal (id_int ha) (ae_of_all _ idDensity_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal conj_int (ae_of_all _ fun t => (conjDensity_pos t).le),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg idDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (conjDensity_pos _).le)]

lemma gamma_real_infinite_line_Icc_eq (ha : 0 < a) :
    (gamma F (.infinite w)).real (F.line (Icc a b)) = ∫ t in Icc a b, idDensity t := by
  rw [Measure.real, gamma_infinite_line,
    ← ofReal_integral_eq_lintegral_ofReal (id_int ha) (ae_of_all _ idDensity_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg idDensity_nonneg)]

private lemma density_error {ρ : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hi : IntegrableOn ρ (Icc a b)) (hρ : ∀ t, 0 < t → |ρ t - 1/2| ≤ idDensity (-t)) :
    |(∫ t in Icc a b, ρ t) - (b-a)/2| ≤ idDensity a := by
  have he : (b-a)/2 = ∫ _t in Icc a b, (1/2:ℝ) := by simp [hab, div_eq_mul_inv]
  rw [he, ← integral_sub hi (integrableOn_const (by simp))]
  calc
    _ ≤ ∫ t in Icc a b, |ρ t - 1/2| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Icc a b, Real.exp (-t) * idDensity a := by
      apply setIntegral_mono_on (hi.sub (integrableOn_const (by simp))).abs
        (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)) measurableSet_Icc
      intro t ht
      refine (hρ t (ha.trans_le ht.1)).trans ?_
      rw [idDensity_neg]
      exact mul_le_mul_of_nonneg_left (idDensity_le ha ht.1) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      have he' := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => -Real.exp (-x)) (f' := fun x => Real.exp (-x))
        (fun x _ => by simpa using! (hasDerivAt_id' x).neg.exp.neg)
        ((by fun_prop : Continuous fun x => Real.exp (-x)).intervalIntegrable a b)
      rw [he']
      refine mul_le_of_le_one_left (idDensity_nonneg _) ?_
      linarith [Real.exp_pos (-b), Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)]

end Infinite

lemma gamma_real_rate (w : Place F) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, τ ≤ a → a ≤ b →
      |(gamma F w).real {x | x.t ∈ Icc a b} - (b-a)| ≤ C ∧
      |(gamma F w).real (F.line (Icc a b)) - (b-a)/w.localDegree| ≤ C := by
  cases w with
  | finite w =>
    have hp := log_pos w
    have hp' := linePeriod_pos w
    have hd : 0 < (w.localDegree : ℝ) := Nat.cast_pos.mpr w.localDegree_pos
    refine ⟨max (Real.log w.p) (linePeriod w / w.localDegree), by positivity, ?_⟩
    intro a b ha hab
    simp only [Measure.real, gamma_finite_Icc_eq w (hτ.trans_le ha),
      gamma_finite_line_Icc_eq w (hτ.trans_le ha), Place.localDegree]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    refine ⟨(card_steps_err hp hab).trans (le_max_left ..), le_trans ?_ (le_max_right ..)⟩
    rw [← sub_div, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (card_steps_err hp' hab) hd.le
  | infinite w =>
    have hd : w.localDegree = 2 :=
      w.localDegree_eq_two_iff.mpr (by
        rw [IPlace.isReal_iff]
        exact NumberField.IsTotallyComplex.complexEmbedding_not_isReal _)
    have hp := idDensity_nonneg τ
    refine ⟨2 * idDensity τ, by positivity, ?_⟩
    intro a b h hab
    have ha := hτ.trans_le h
    have hl := idDensity_le hτ h
    have hi := density_error ha hab (id_int ha) (fun t ht => by
      rw [← idDensity_pos_sub ht, sub_sub_cancel, abs_of_nonneg (idDensity_nonneg _)])
    have hc := density_error ha hab conj_int (fun t ht => by
      rw [← conjDensity_add_neg t, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg,
        abs_of_pos (conjDensity_pos _)]
      exact conjDensity_le_idDensity (neg_ne_zero.mpr ht.ne'))
    rw [gamma_real_infinite_Icc_eq w ha, gamma_real_infinite_line_Icc_eq w ha]
    simp only [Place.localDegree, hd, Nat.cast_ofNat]
    rw [abs_le] at hi hc
    rw [abs_le, abs_le]
    constructor <;> constructor <;> linarith

lemma gamma_Icc_lt_top (w : Place F) (ha : 0 < a) (b : ℝ) :
    gamma F w {x | x.t ∈ Icc a b} < ⊤ := by
  cases w with
  | finite w => rw [gamma_finite_Icc_eq w ha]; exact ENNReal.ofReal_lt_top
  | infinite w =>
    refine (gamma_infinite_Icc_le w ha).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma gamma_neg_Icc_le (w : Place F) (a b : ℝ) :
    gamma F w {x | x.t ∈ Icc (-b) (-a)} ≤
      ENNReal.ofReal (Real.exp (-a)) * gamma F w {x | x.t ∈ Icc a b} := by
  let s := {x : F.Time | x.t ∈ Icc (-b) (-a)}
  let r := {x : F.Time | x.t ∈ Icc a b}
  have hs : MeasurableSet s := measurableSet_Icc.preimage (by fun_prop)
  have hr : MeasurableSet r := measurableSet_Icc.preimage (by fun_prop)
  calc
    _ = ∫⁻ x, s.indicator (fun _ => 1) x ∂gamma F w := by rw [lintegral_indicator hs, setLIntegral_const, one_mul]
    _ ≤ ∫⁻ x, r.indicator (fun _ => ENNReal.ofReal (Real.exp (-a))) x ∂gamma F w := by
      rw [← lintegral_gamma_inv F w (measurable_const.indicator hs)]
      apply lintegral_mono
      intro x
      dsimp only
      by_cases h : x⁻¹ ∈ s
      · have hx : x ∈ r := ⟨neg_le_neg_iff.mp h.2, neg_le_neg_iff.mp h.1⟩
        rw [indicator_of_mem h, indicator_of_mem hx, mul_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.2)
      rw [indicator_of_notMem h, mul_zero]
      exact bot_le
    _ = _ := by rw [lintegral_indicator hr, setLIntegral_const]

lemma gamma_negative_tail (w : Place F) {τ : ℝ} (hτ : 0 < τ) :
    gamma F w {x | x.t ≤ -τ} < ⊤ := by
  let s (n : ℕ) := {x : F.Time | x.t ∈ Icc (-(τ+n+1)) (-(τ+n))}
  have hu : {x : F.Time | x.t ≤ -τ} ⊆ ⋃ n, s n := by
    intro x hx
    change x.t ≤ -τ at hx
    refine mem_iUnion.mpr ⟨⌊-x.t-τ⌋₊, ?_, ?_⟩
    · linarith [Nat.lt_floor_add_one (-x.t-τ)]
    · linarith [Nat.floor_le (show 0 ≤ -x.t-τ by linarith)]
  refine lt_of_le_of_lt ((measure_mono hu).trans (measure_iUnion_le s)) ?_
  obtain ⟨C,_,hC⟩ := gamma_real_rate w hτ
  have hb (n : ℕ) : gamma F w (s n) ≤
      ENNReal.ofReal (Real.exp (-1))^n * ENNReal.ofReal (1+C) := by
    refine (gamma_neg_Icc_le w _ _).trans ?_
    apply mul_le_mul'
    · rw [← ENNReal.ofReal_pow (by positivity), ← Real.exp_nat_mul]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    · rw [← ENNReal.ofReal_toReal (gamma_Icc_lt_top w (show 0 < τ + n by positivity) _).ne]
      apply ENNReal.ofReal_le_ofReal
      have h := le_of_abs_le (hC (τ+n) (τ+n+1) (by simp) (by linarith)).1
      rw [Measure.real] at h
      linarith
  refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt ?_)) ENNReal.ofReal_lt_top
  rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
  norm_num

lemma gamma_radius_le (w : Place F) (U : ℝ) :
    gamma F w {x | 2 ≤ x.R ∧ x.R ≤ U} ≤ ENNReal.ofReal (2 * Real.log U) := by
  rcases lt_or_ge U 2 with h|h
  · have he : {x : F.Time | 2 ≤ x.R ∧ x.R ≤ U} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => h.not_ge (hx.1.trans hx.2)
    rw [he]
    simp
  have e : {x : F.Time | 2 ≤ x.R ∧ x.R ≤ U} = {x | x.t ∈ Icc (Real.log 2) (Real.log U)} := by
    ext x
    simp [TimeType.R, Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2),
      Real.le_log_iff_exp_le (by linarith : 0 < U)]
  rw [e]
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab := Real.log_le_log (by norm_num) h
  cases w with
  | finite w =>
    rw [gamma_finite_Icc_eq w ha]
    exact ENNReal.ofReal_le_ofReal ((card_steps_le (log_pos w) ha hab).trans (by linarith))
  | infinite w =>
    refine (gamma_infinite_Icc_le w ha).trans ?_
    have he : idDensity (Real.log 2) = 1 := by
      rw [idDensity_of_pos ha, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [he, mul_one, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
