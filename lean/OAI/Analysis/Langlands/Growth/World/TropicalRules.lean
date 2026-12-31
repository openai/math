module

public import OAI.Analysis.Langlands.Growth.World.TacticRules

/-!
# Tropical tactic: log comparisons

These rules reuse the conventions of `TacticRules`, except we keep
*sign* atoms and *price* atoms separate. Signs have only comparisons with 0.
Prices are logarithms (here wrapped in `price`); they are subject to linear
inequalities guarded by signs. Nonpositive scalars are allowed in estimates.
-/

@[expose] public section

namespace OAI.Analysis.Langlands.Growth.World
variable (w : World)

def price (x : w.K) := w.log x

lemma priceLE (x y : w.K) (h : x ≤ y) :
    (0 < x → 0 < y ∧ w.price x ≤ w.price y) ∧
    (0 ≤ x → 0 ≤ y) := by
  refine ⟨fun hx => ⟨hx.trans_le h, ?_⟩, fun h' => h'.trans h⟩
  have hy := hx.trans_le h
  unfold price
  rw [ ← w.exp_le_exp, w.exp_log hx.ne', w.exp_log hy.ne',
    abs_of_pos hx, abs_of_pos hy]
  exact h

lemma priceLT (x y : w.K) (h : x < y) :
    (0 ≤ x → 0 < y) ∧
    (0 < x → w.price x < w.price y) := by
  refine ⟨fun h' => h'.trans_lt h, fun hx => ?_⟩
  have hy := hx.trans h
  unfold price
  rw [← w.exp_lt_exp, w.exp_log hx.ne', w.exp_log hy.ne', abs_of_pos hx, abs_of_pos hy]
  exact h

lemma priceMul (x y : w.K) :
    (0 ≤ x → 0 ≤ y → 0 ≤ w.mul x y) ∧
    (0 < x → 0 < y → 0 < w.mul x y) ∧
    (0 < w.mul x y →
      w.price (w.mul x y) = w.plus (w.price x) (w.price y) ∧
      (0 ≤ x → 0 < y) ∧ (0 ≤ y → 0 < x)) := by
  refine ⟨mul_nonneg, mul_pos, fun h => ?_⟩
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp h.ne'
  exact ⟨w.log_mul hx hy, pos_of_mul_pos_right h, pos_of_mul_pos_left h⟩

lemma priceDiv (x y : w.K) :
    (0 ≤ x → 0 ≤ y → 0 ≤ w.div x y) ∧
    (0 < x → 0 < y → 0 < w.div x y) ∧
    (0 < w.div x y →
      w.plus (w.price (w.div x y)) (w.price y) = w.price x ∧
      (0 ≤ x → 0 < y) ∧ (0 ≤ y → 0 < x)) := by
  refine ⟨div_nonneg, div_pos, fun h => ?_⟩
  obtain ⟨hx, hy⟩ := div_ne_zero_iff.mp h.ne'
  unfold price plus
  rw [← w.log_mul h.ne' hy, div, div_mul_cancel₀ _ hy]
  rcases div_pos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨rfl, fun _ => hy, fun _ => hx⟩
  · exact ⟨rfl, fun h => (h.not_gt hx).elim, fun h => (h.not_gt hy).elim⟩

lemma priceInv (x : w.K) :
    (0 ≤ x → 0 ≤ w.inv x) ∧ (0 < x → 0 < w.inv x) ∧
    (0 < w.inv x → 0 < x ∧ w.plus (w.price (w.inv x)) (w.price x) = 0) := by
  simp [inv, plus, price, w.log_inv]

lemma priceSqrt (x : w.K) :
    0 ≤ w.sqrt x ∧ (0 < x → 0 < w.sqrt x) ∧
    (0 < w.sqrt x → 0 < x ∧ w.plus (w.price (w.sqrt x)) (w.price (w.sqrt x)) = w.price x) :=
  let h := w.sqrtRules x
  ⟨h.1, h.2.1, fun e => ⟨h.2.2.1 e, h.2.2.2 (h.2.2.1 e).le⟩⟩

def vote (x y : w.K) := x - y

private lemma priceAddUpper (x y : w.K) (hp : 0 < x + y) (h : y ≤ x) :
    0 < x ∧ w.price (x + y) ≤ w.plus w.ln2 (w.price x) := by
  have e : x + y ≤ 2 * x := by rw [two_mul]; exact add_le_add le_rfl h
  have hx := pos_of_mul_pos_right (hp.trans_le e) (by norm_num)
  refine ⟨hx, ((w.priceLE _ _ e).1 hp).2.trans ?_⟩
  exact (w.log_mul (by norm_num : (2 : w.K) ≠ 0) hx.ne').le

lemma priceAdd (x y : w.K) :
    (0 ≤ x → 0 ≤ y → 0 ≤ w.add x y) ∧
    (0 < x → 0 ≤ y → 0 < w.add x y ∧ w.price x ≤ w.price (w.add x y)) ∧
    (0 ≤ x → 0 < y → 0 < w.add x y ∧ w.price y ≤ w.price (w.add x y)) ∧
    (0 < w.add x y →
      (0 ≤ w.vote x y →
        0 < x ∧ w.price (w.add x y) ≤ w.plus w.ln2 (w.price x)) ∧
      (w.vote x y < 0 →
        0 < y ∧ w.price (w.add x y) ≤ w.plus w.ln2 (w.price y))) := by
  unfold add vote
  refine ⟨add_nonneg,
    fun hx hy => (w.priceLE _ _ (le_add_of_nonneg_right hy)).1 hx,
    fun hx hy => (w.priceLE _ _ (le_add_of_nonneg_left hx)).1 hy,
    fun hp => ⟨fun h => w.priceAddUpper _ _ hp (sub_nonneg.mp h), fun h => ?_⟩⟩
  rw [add_comm] at hp ⊢
  exact w.priceAddUpper _ _ hp (sub_neg.mp h).le

lemma priceMx (x y : w.K) :
    (0 ≤ x → 0 ≤ w.mx x y) ∧ (0 ≤ y → 0 ≤ w.mx x y) ∧
    (0 < x → 0 < w.mx x y ∧ w.price x ≤ w.price (w.mx x y)) ∧
    (0 < y → 0 < w.mx x y ∧ w.price y ≤ w.price (w.mx x y)) ∧
    (0 < w.mx x y →
      (0 ≤ w.vote x y → 0 < x ∧ w.price (w.mx x y) ≤ w.price x) ∧
      (w.vote x y < 0 → 0 < y ∧ w.price (w.mx x y) ≤ w.price y)) := by
  have hx := w.priceLE _ _ (le_max_left x y)
  have hy := w.priceLE _ _ (le_max_right x y)
  refine ⟨hx.2, hy.2, hx.1, hy.1, fun hp => ⟨?_, ?_⟩⟩
  · exact fun h => (w.priceLE _ _ (max_le le_rfl (sub_nonneg.mp h))).1 hp
  · exact fun h => (w.priceLE _ _ (max_le (sub_neg.mp h).le le_rfl)).1 hp

lemma priceMag (x : w.K) :
    0 ≤ w.mag x ∧ (0 < x → 0 < w.mag x) ∧
    (0 < w.mag x → w.price (w.mag x) = w.price x ∧ (0 ≤ x → 0 < x)) :=
  ⟨abs_nonneg _, fun h => w.mag_pos.mpr h.ne', fun h =>
    ⟨w.logMagRule x, fun hx => lt_of_le_of_ne hx (w.mag_pos.mp h).symm⟩⟩

lemma pricePow (x y : w.K) :
    (0 ≤ x → 0 ≤ w.rpow x y) ∧ (0 < x → 0 < w.rpow x y) :=
  ⟨(w.rpowCommon x y).1, (w.rpowCommon x y).2.1⟩

lemma pricePowNZ (x y : w.K) (hy : y ≠ 0) :
    0 < w.rpow x y → 0 ≤ x → 0 < x := by
  intro h hx
  apply lt_of_le_of_ne hx
  rintro rfl
  exact h.ne' (w.zero_rpow hy)

lemma pricePowZero (x y : w.K) (hy : y = 0) :
    0 < w.rpow x y ∧ w.price (w.rpow x y) = 0 := by
  rw [hy, w.rpow_zero]; exact ⟨zero_lt_one, w.log_one⟩

lemma pricePowPos (x y : w.K) (n d : ℕ) (h : w.Q y n d) :
    0 < x → w.scale d (w.price (w.rpow x y)) = w.scale n (w.price x) :=
  fun hx => w.timesNonneg _ _ _ _ _ h (w.rpowLog x y hx.le)

lemma pricePowNeg (x y : w.K) (n d : ℕ) (h : w.Q y (-n) d) :
    0 < x → w.plus (w.scale d (w.price (w.rpow x y))) (w.scale n (w.price x)) = 0 :=
  fun hx => w.timesNeg _ _ _ _ _ h (w.rpowLog x y hx.le)

lemma priceNeZero (x : w.K) (hx : x ≠ 0) : 0 ≤ x → 0 < x :=
  fun h => lt_of_le_of_ne h hx.symm

lemma priceNeZero' (x : w.K) (hx : 0 ≠ x) : 0 ≤ x → 0 < x := w.priceNeZero x hx.symm

lemma priceLn : 0 < w.ln2 := w.ln2Bounds.1

lemma priceLEEq (x y : w.K) (h : x = y) : x ≤ y := h.le

lemma priceGEEq (x y : w.K) (h : x = y) : y ≤ x := h.ge

lemma priceOfNotLT (x y : w.K) (h : ¬ x < y) : y ≤ x := le_of_not_gt h

lemma priceOfNotLE (x y : w.K) (h : ¬ x ≤ y) : y < x := lt_of_not_ge h

lemma priceZero (x : w.K) (h : x = 0) : 0 ≤ x ∧ x ≤ 0 := ⟨h.ge, h.le⟩

lemma priceExp (x : w.K) : 0 < w.exp x := w.exp_pos x

end OAI.Analysis.Langlands.Growth.World
