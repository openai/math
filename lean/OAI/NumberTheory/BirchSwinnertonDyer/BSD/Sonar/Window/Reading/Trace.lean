module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Abel
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.Audio


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Reading

open BSDSpec Abelian BSDSpec.Sonar Windows Cut
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology

/-! ## Making a local bound global -/

/-- Useful for errors that accrue on an exponential scale. -/
private theorem pile {E : Type} [NormedAddCommGroup E] (f : ℝ → E) {M : ℝ}
    (loc : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ a+1 → ‖f b - f a‖ ≤ M * (exp b / a)) :
    ∃ C : ℝ, ∀ b : ℝ, 1 ≤ b → ‖f b‖ ≤ C * (exp b / b) := by
  let C := 10 * (‖f 1‖ + |M|)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge b
  induction n generalizing b with
  | zero => simp at hn; linarith
  | succ n ih =>
    push_cast at hn
    have hb' : 0 < b := by linarith
    obtain ⟨a, ha, hab, hab', hprev⟩ : ∃ a, 1 ≤ a ∧ a ≤ b ∧ b ≤ a+1 ∧
        ‖f a‖ ≤ (C*(2/5)) * (exp b / a) := by
      by_cases h : b ≤ 2
      · refine ⟨1, le_rfl, hb, by linarith, ?_⟩
        rw [div_one]
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr hb'.le))
        unfold C; linarith [abs_nonneg M, norm_nonneg (f 1)]
      · have ha : 1 ≤ b-1 := by linarith
        refine ⟨b-1, ha, by linarith, by linarith, (ih (b-1) ha (by linarith)).trans ?_⟩
        rw [exp_sub, div_eq_mul_inv _ (exp 1), mul_comm (exp b), mul_div_assoc, ← mul_assoc]
        gcongr
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        linarith [exp_one_gt_d9]
    calc
      _ ≤ ‖f b - f a‖ + ‖f a‖ := sub_le_iff_le_add.mp (norm_sub_norm_le ..)
      _ ≤ (M + C*(2/5)) * (exp b / a) := by
        rw [add_mul]
        exact add_le_add (loc a b ha hab hab') hprev
      _ ≤ (C/2) * (exp b / (b/2)) := by
        have : M + C*(2/5) ≤ C/2 := by
          dsimp only [C]; linarith [le_abs_self M, norm_nonneg (f 1)]
        gcongr
        linarith
      _ = _ := by field_simp

variable {K : Type} [Field K] [NumberField K] {A : Points K} {m : ℂ → ℝ}

/-! ## Weighted sum vs log product error -/

private theorem weight_bound (h : Reading A m) :
    ∃ C : ℝ, ∀ b : ℝ, 1 ≤ b →
      ‖log (ratio A b) * exp b - weighted A exp b‖ ≤ C * (exp b / b) := by
  obtain ⟨C, hC, k⟩ := h.bounded
  apply pile (fun t => log (ratio A t) * exp t - weighted A exp t)
    (M := 2*C + A.rank)
  intro a b ha hab hab'
  let g := fun t => exp t / t
  have ha' : 0 < a := by positivity
  have bound (t : ℝ) (ht : t ∈ Icc a b) : ‖g t‖ ≤ exp b / a := by
    have : 0 < t := ha'.trans_le ht.1
    rw [Real.norm_of_nonneg (show 0 ≤ g t from div_nonneg (exp_pos _).le this.le)]
    unfold g
    obtain ⟨hat, htb⟩ := ht
    gcongr
  rw [sub_sub_sub_comm,
    h.abel ha' hab (φ' := exp) (fun t _ => hasDerivAt_exp t) continuous_exp.continuousOn]
  convert! (norm_sub_le (∫ t in a..b, error A t * g t)
      ((A.rank : ℝ) * ∫ t in a..b, g t)).trans ?_ using 2
  · dsimp only [g]
    ring
  · rw [add_mul, norm_mul, Real.norm_natCast]
    refine add_le_add ((k a b ha hab).2 g _ bound |>.trans ?_) (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    · gcongr; linarith
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := exp b / a) ?_).trans
        (mul_le_of_le_one_right (by positivity) (abs_le.mpr (by constructor <;> linarith)))
      rw [uIoc_of_le hab]; exact fun t ht => bound t ⟨ht.1.le, ht.2⟩

/-! ## Weighted sum vs trace -/

private theorem weight_trace_bound (hA : A.IsAV) :
    ∃ C : ℝ, ∀ b : ℝ, 1 ≤ b →
      ‖(weighted A exp b : ℂ) + normalizedTrace A (exp b) * exp b‖ ≤ C * (exp b / b) := by
  let c := fun v => ((weight A v * exp (slot v) : ℝ) : ℂ) + tones A.euler v 1
  let W := fun b => ∑ v ∈ (slot_ladder K).top b, c v
  have eqn (b) : (weighted A exp b : ℂ) + normalizedTrace A (exp b) * exp b = W b := by
    rw [weighted, (slot_ladder K).front_self, normalizedTrace,
      div_mul_cancel₀ _ (by exact_mod_cast (exp_pos b).ne'),
      finsum_eq_sum_of_support_subset _ (s := (slot_ladder K).top b),
      Complex.ofReal_sum, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [_root_.ite_eq_left (slot_le.mp ((slot_ladder K).mem_top.mp hv))]
    · intro v hv
      exact (slot_ladder K).mem_top.mpr (slot_le.mpr (by_contra fun k => hv (_root_.ite_eq_right k)))
  simp only [eqn]
  obtain ⟨D, hD⟩ := hA.log_error
  have cost (v) : ‖c v‖ ≤ |D| := by
    dsimp only [c, weight, slot]
    rw [exp_log (by exact_mod_cast (band K).q_pos v), mul_comm (log _), Complex.ofReal_mul,
      Complex.ofReal_natCast]
    exact le_trans (by simpa only [pow_one] using hD v 1 one_pos) (le_abs_self _)
  obtain ⟨C, hC⟩ := chebyshev K
  classical
  apply pile W (M := |D| * C)
  intro a b ha hab _
  have ha' : 0 < a := by positivity
  dsimp only [W]
  rw [← Finset.sum_sdiff_eq_sub (fun v hv =>
      (slot_ladder K).mem_top.mpr (((slot_ladder K).mem_top.mp hv).trans hab)),
    mul_assoc, ← mul_div_assoc, ← mul_div_assoc]
  refine (le_div_iff₀ ha').mpr ?_
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) ha'.le).trans ?_
  let s := (slot_ladder K).top b \ (slot_ladder K).top a
  specialize hC (exp b) (one_le_exp_iff.mpr (ha'.le.trans hab)) s
    (fun _ hv => slot_le.mp ((slot_ladder K).mem_top.mp (Finset.mem_sdiff.mp hv).1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hC (abs_nonneg D))
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum (fun v hv => mul_le_mul (cost v) ?_ ha'.le (abs_nonneg D))
  exact le_of_not_ge (fun k => (Finset.mem_sdiff.mp hv).2 ((slot_ladder K).mem_top.mpr k))

/-! ## Comparing -/

private theorem bound (h : Reading A m) (hA : A.IsAV) :
    (fun y => log (ratio A y) + normalizedTrace A (exp y)) =O[atTop]
      (fun y : ℝ => 1 / y) := by
  obtain ⟨C, hC⟩ := h.weight_bound
  obtain ⟨D, hD⟩ := weight_trace_bound hA
  refine isBigO_iff.mpr ⟨C+D, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with y hy
  have hC' := hC y hy
  rw [← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul] at hC'
  apply le_of_mul_le_mul_right _ (exp_pos y)
  rw [norm_of_nonneg (by positivity), mul_assoc, one_div_mul_eq_div]
  have g := (norm_add_le ..).trans (add_le_add hC' (hD y hy))
  rwa [← add_assoc, sub_add_cancel, ← add_mul, norm_mul,
    Complex.norm_real, norm_of_nonneg (exp_pos y).le, ← add_mul] at g

public theorem trace_result (h : Reading A m) (hA : A.IsAV) :
    ((fun y => log (ratio A y) + normalizedTrace A (exp y)) =O[atTop]
      (fun y : ℝ => 1 / y)) ∧
    (Historical A ↔ Tendsto (normalizedTrace A) atTop (𝓝 0)) := by
  refine ⟨h.bound hA, ?_⟩
  rw [h.historical_iff_complex, transfer (g := fun y => -normalizedTrace A (exp y)) (by
    simp only [sub_neg_eq_add]
    exact (h.bound hA).trans_tendsto (tendsto_const_nhds.div_atTop tendsto_id))]
  constructor
  · intro k
    have l := k.neg.comp tendsto_log_atTop
    simp only [Function.comp_def, neg_neg, neg_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx using by rw [exp_log hx]
  · intro k
    simpa only [Function.comp_def, neg_zero] using (k.comp tendsto_exp_atTop).neg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Reading
