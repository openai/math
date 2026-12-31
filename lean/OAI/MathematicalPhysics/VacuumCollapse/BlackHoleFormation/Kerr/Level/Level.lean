module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Four levels for time-weighted estimates

The time weights here are for **compact-region** estimates
(`x ≥ c > 0`), and also to specify the exponents in the far-end weights.
Step less than one, to bill time-weight derivative errors in the highest
order compact energy to the preceding level. The last two levels both
exceed one (for L¹). We estimate through fewer derivatives at higher
levels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

abbrev Level := Fin 4

namespace Level

/-- Number of derivatives estimated, given baseline `N`. -/
def order (l : Level) (N : ℕ) : ℕ := N - 5*l.val

/-- Temporal weight exponent for **squared** quantities. -/
def expo (l : Level) : ℝ :=
  match l.val with
  | 0 => 0
  | 1 => 5/8
  | 2 => 5/4
  | _ => 3/2

/-- Compact-region temporal weight for **unsquared** quantities. -/
def weight (l : Level) (t : ℝ) : ℝ := (1+t)^(l.expo/2)

variable (l : Level)

@[simp] lemma expo_zero : (0 : Level).expo = 0 := rfl
@[simp] lemma expo_one : (1 : Level).expo = 5/8 := rfl
@[simp] lemma expo_two : (2 : Level).expo = 5/4 := rfl
@[simp] lemma expo_three : (3 : Level).expo = 3/2 := rfl

lemma expo_nonneg : 0 ≤ l.expo := by fin_cases l <;> norm_num [expo]
lemma expo_le : l.expo ≤ 3/2 := by fin_cases l <;> norm_num [expo]

lemma lower (hl : l ≠ 0) : ∃ k : Level, k < l ∧ l.expo < k.expo + 1 := by
  fin_cases l
  · exact (hl rfl).elim
  · exact ⟨0, by decide, by norm_num [expo]⟩
  · exact ⟨1, by decide, by norm_num [expo]⟩
  · exact ⟨2, by decide, by norm_num [expo]⟩

variable {t : ℝ}

@[simp] lemma weight_zero : l.weight 0 = 1 := by simp [weight]

lemma one_le_weight (ht : 0 ≤ t) : 1 ≤ l.weight t :=
  Real.one_le_rpow (le_add_of_nonneg_right ht) (div_nonneg l.expo_nonneg zero_le_two)

lemma weight_pos (ht : 0 ≤ t) : 0 < l.weight t := one_pos.trans_le (l.one_le_weight ht)

lemma weight_le (ht : 0 ≤ t) : l.weight t ≤ (3 : Level).weight t :=
  Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right ht)
    (div_le_div_of_nonneg_right l.expo_le zero_le_two)

lemma weight_sq (ht : 0 ≤ t) : l.weight t ^ 2 = (1+t)^l.expo := by
  rw [weight, pow_two, ← Real.rpow_add (add_pos_of_pos_of_nonneg one_pos ht), add_halves]

open scoped ContDiff in
lemma cd_weight (ht : 0 ≤ t) : ContDiffAt ℝ ∞ l.weight t :=
  (contDiffAt_const.add contDiffAt_id).rpow contDiffAt_const (by positivity)

lemma deriv_weight (ht : 0 ≤ t) :
    deriv l.weight t = l.expo / 2 * l.weight t / (1+t) := by
  have ht' := add_pos_of_pos_of_nonneg one_pos ht
  unfold weight
  rw [((hasDerivAt_id' t).const_add 1 |>.rpow_const (p := l.expo / 2)
    (Or.inl ht'.ne')).deriv, Real.rpow_sub_one ht'.ne', one_mul, mul_div_assoc]

lemma order_le (N : ℕ) : l.order N ≤ N := Nat.sub_le _ _

lemma order_ge (N : ℕ) : N - 15 ≤ l.order N := by unfold order; omega

lemma order_add (N K : ℕ) (hN : 15 ≤ N) :
    l.order (N+K) = l.order N + K := by unfold order; omega

variable {l}

lemma add_le_order {N : ℕ} (hN : 15 ≤ N) {k : Level} (h : k < l) :
    l.order N + 5 ≤ k.order N := by
  change k.val < l.val at h
  unfold order
  omega

end Level

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
