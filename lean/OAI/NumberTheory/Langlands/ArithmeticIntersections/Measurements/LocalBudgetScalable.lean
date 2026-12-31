module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Converting slot scores to scales

Realize any bounded scores by a scalar multiple, using integral powers
of a single fixed element. This gives the scalability property for the local budget.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open OC Literal Filter Oscillator

variable {p : ℕ} [Fact p.Prime] {s : Scale}

private lemma realize (f : Frame s) {X : Space s} (c : Scores X)
    (x : QpBar p) (hx : 1 < ‖x‖) (n : ∀ i, X.basis i → ℤ)
    (h : ∀ i a, n i a * Real.log ‖x‖ ≤ c.val i a * f.k i + Real.log ‖x‖) :
    (localBudget f p).Realize c (fun i a => x ^ n i a) := by
  have hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, ∀ a,
      Grade (x ^ n i a) (-(c.val i a + ε) * f.k i) := by
    intro ε hε
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ) |>.comp f.k_grows).eventually
        (eventually_ge_atTop (Real.log ‖x‖ / ε))] with i hi a
    replace hi : Real.log ‖x‖ ≤ (f.k i : ℝ) * ε := (div_le_iff₀ hε).mp hi
    rw [Grade, norm_zpow, ← Real.log_le_iff_le_exp (by positivity), Real.log_zpow]
    linarith [h i a]
  refine ⟨⟨?_,?_⟩,hs⟩
  · filter_upwards [stages_eventually_mem p x] with E hE
    exact .of_forall (fun i => Set.range_subset_iff.mpr fun _ => E.toSubfield.zpow_mem hE _)
  · obtain ⟨C,hC⟩ := c.bound
    use |C| + 1
    filter_upwards [hs 1 one_pos, hC] with i hi hc
    rintro _ ⟨a,rfl⟩
    apply (hi a).mono
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    have : c.val i a ≤ |C| := (le_abs_self _).trans ((hc a).trans (le_abs_self _))
    gcongr
    exact f.k_le _

lemma localBudget_scalable (f : Frame s) (p : ℕ) [Fact p.Prime] :
    (localBudget f p).Scalable := by
  obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm (QpBar p)
  have hpos : 0 < Real.log ‖x‖ := Real.log_pos hx
  intro X c
  let n := fun i a => ⌊c.val i a * f.k i / Real.log ‖x‖⌋
  refine ⟨_, realize f c x hx n ?_, _, realize f (-c) x hx (fun i a => -n i a) ?_, ?_⟩
  · intro i a
    exact ((le_div_iff₀ hpos).mp (Int.floor_le _)).trans (le_add_of_nonneg_right hpos.le)
  · intro i a
    rw [Int.cast_neg]
    have := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (c.val i a * f.k i / Real.log ‖x‖))
    change _ ≤ -c.val i a * _ + _
    unfold n
    linarith
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (by positivity)
    exact .of_forall fun i a => by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hx0)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
