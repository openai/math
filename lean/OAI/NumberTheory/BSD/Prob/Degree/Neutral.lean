module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-!
# Neutral degree

The semistable-of-slope-zero condition, including zero length. We provide the
basic call/put formulation as well as lattice closure of the zero face and
behavior on restrictions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L : Type*} [RankLat L] (D : Degree L)

/-- A neutral degree is semistable of slope zero: nonpositive degrees,
and whole degree zero. -/
structure Neutral : Prop where
  top : D.d ⊤ = 0
  nonpos (x) : D.d x ≤ 0

lemma neutral_iff : D.Neutral ↔ D.d ⊤ = 0 ∧ ∀ x, D.reg x → D.d x ≤ 0 := by
  refine ⟨fun h => ⟨h.top, fun x _ => h.nonpos x⟩, fun h => ⟨h.1, fun x => ?_⟩⟩
  by_cases hx : D.reg x
  · exact h.2 x hx
  · exact (D.d_eq_zero hx).le

variable {D}

@[simp] lemma neutral_zero : (0 : Degree L).Neutral := ⟨rfl, fun _ => le_refl _⟩

lemma Neutral.extd_nonpos (h : D.Neutral) (x : L) : D.extd x ≤ 0 := by
  by_cases hx : D.reg x
  · rw [D.extd_eq hx]; exact WithBot.coe_le_coe.mpr (h.nonpos x)
  · rw [D.extd_not hx]; exact bot_le

lemma Neutral.callBetween (h : D.Neutral) {a b : L} (hab : a ≤ b)
    (ha : D.reg a) (hb : D.reg b) (ha0 : D.d a = 0) (hb0 : D.d b = 0) (s : ℝ) :
    D.callBetween a b s = max (-s) 0 * (len b - len a) := by
  refine le_antisymm ?_ ?_
  · refine D.callBetween_le ha hab fun x _ hlo hhi => ?_
    rw [ha0, sub_zero, sub_eq_add_neg _ (s * _), ← neg_mul]
    refine (add_le_of_nonpos_left (h.nonpos x)).trans ?_
    exact mul_le_mul (le_max_left ..) (sub_le_sub (len_mono hhi) le_rfl)
      (sub_nonneg.mpr (len_mono hlo)) (le_max_right ..)
  · rcases le_total 0 (-s) with h' | h'
    · simpa only [max_eq_left h', neg_mul, ha0, hb0, sub_zero, zero_sub]
        using D.le_callBetween hb hab le_rfl s
    · rw [max_eq_right h', zero_mul]
      exact D.callBetween_nonneg ha hab s

lemma Neutral.call (h : D.Neutral) (s : ℝ) :
    D.call s = max (-s) 0 * total L := by
  simpa using h.callBetween bot_le D.reg_bot D.reg_top D.d_bot h.top s

lemma Neutral.putBetween (h : D.Neutral) {a b : L} (hab : a ≤ b)
    (ha : D.reg a) (hb : D.reg b) (ha0 : D.d a = 0) (hb0 : D.d b = 0) (s : ℝ) :
    D.putBetween a b s = max s 0 * (len b - len a) := by
  rw [Degree.putBetween, h.callBetween hab ha hb ha0 hb0, ha0, hb0, sub_zero, sub_zero,
      ← add_mul, ← max_add_add_right, neg_add_cancel, zero_add, max_comm 0 s]

lemma Neutral.put (h : D.Neutral) (s : ℝ) :
    D.put s = max s 0 * total L := by
  simpa using h.putBetween bot_le D.reg_bot D.reg_top D.d_bot h.top s

lemma Neutral.call_zero (h : D.Neutral) : D.call 0 = 0 := by simp [h.call]
lemma Neutral.put_zero (h : D.Neutral) : D.put 0 = 0 := by simp [h.put]

lemma neutral_iff_call (D : Degree L) : D.Neutral ↔ D.d ⊤ = 0 ∧ D.call 0 = 0 := by
  refine ⟨fun h => ⟨h.top, h.call_zero⟩, fun h =>
    D.neutral_iff.mpr ⟨h.1, fun x hx => ?_⟩⟩
  simpa only [h.2, zero_mul, sub_zero] using D.le_call hx 0

lemma neutral_iff_call_put (D : Degree L) : D.Neutral ↔ D.call 0 = 0 ∧ D.put 0 = 0 := by
  refine ⟨fun h => ⟨h.call_zero, h.put_zero⟩, fun h =>
    D.neutral_iff_call.mpr ⟨?_, h.1⟩⟩
  simpa [D.put_eq, h.1] using h.2

lemma Neutral.zero_inf (h : D.Neutral) {x y : L} (hx : D.reg x) (hy : D.reg y)
    (hx0 : D.d x = 0) (hy0 : D.d y = 0) : D.d (x ⊓ y) = 0 := by
  have h0 := D.supermod hx hy
  rw [hx0, hy0, add_zero] at h0
  exact le_antisymm (h.nonpos _) (h0.trans (add_le_of_nonpos_right (h.nonpos _)))

lemma Neutral.zero_sup (h : D.Neutral) {x y : L} (hx : D.reg x) (hy : D.reg y)
    (hx0 : D.d x = 0) (hy0 : D.d y = 0) : D.d (x ⊔ y) = 0 := by
  have h0 := D.supermod hx hy
  rw [hx0, hy0, add_zero] at h0
  exact le_antisymm (h.nonpos _) (h0.trans (add_le_of_nonpos_left (h.nonpos _)))

lemma Neutral.restrict (h : D.Neutral) {L' : Type*} [RankLat L'] {f : L' → L}
    {rb rt fi fs} (hb : D.d (f ⊥) = 0) (ht : D.d (f ⊤) = 0) :
    (D.restrict f rb rt fi fs).Neutral := by
  rw [neutral_iff]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [D.d_restrict rt, hb, ht, sub_zero]
  · change D.reg (f x) at hx
    rw [D.d_restrict hx, hb, sub_zero]
    exact h.nonpos _

lemma Neutral.interval (h : D.Neutral) {a b : L} [Fact (a ≤ b)] {ha : D.reg a} {hb : D.reg b}
    (ha0 : D.d a = 0) (hb0 : D.d b = 0) :
    (D.interval ha hb).Neutral := h.restrict ha0 hb0

lemma Neutral.scale (h : D.Neutral) (c : ℝ) : (D.scale c).Neutral := by
  refine ⟨?_, fun x => ?_⟩
  · rw [d_scale_eq, h.top, mul_zero]
  · rw [d_scale_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (h.nonpos _)

end OAI.NumberTheory.BSD.Degree
