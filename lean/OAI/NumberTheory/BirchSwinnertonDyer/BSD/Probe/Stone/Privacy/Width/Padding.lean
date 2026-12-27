module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Digits


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped Pointwise ENNReal

namespace BSD.Probe.Stone.Privacy.Width
open RAb

universe u

private theorem arith (x : ℝ≥0∞) (s a b c : ℝ) (hs : 0 ≤ s) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (h : a ≤ c * b)
    (hx : x + ENNReal.ofReal (s * Real.log b) ≤ ENNReal.ofReal (s * Real.log a)) :
    x ≤ ENNReal.ofReal (s * Real.log c) := by
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (hx.trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hs (Real.log_nonneg hc))
      (mul_nonneg hs (Real.log_nonneg hb)), ← mul_add,
      ← Real.log_mul (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) hs)

section

variable {P : Probe.{u}} {B : P.Stone} {S q : B.Privacy} {s : ℝ}
variable {M : Type u} [AddCommGroup M]

theorem padding (hs : S.Width q s) {A D : Set M} (ha : A.Finite) (hd : D.Finite)
    (hne : D.Nonempty) {c : ℝ} (hc : 1 ≤ c)
    (h : (A - D).ncard ≤ c * (D.ncard : ℝ)) :
    Probe.h (S.box q A) (S.box q D) ≤ ENNReal.ofReal (s * Real.log c) := by
  rcases A.eq_empty_or_nonempty with rfl | ha'
  · simp
  have hh := h_add_le_sub (S.box q A) (S.box q D)
  rw [← box_sub S q ha' hne, ← Part.bot_eq_zero, hs.h_box hd, hs.h_box (ha.sub hd)] at hh
  refine arith _ _ _ _ _ hs.nonneg ?_ ?_ hc h hh
  · exact_mod_cast (show 1 ≤ _ from (ha'.sub hne).ncard_pos (ha.sub hd))
  · exact_mod_cast (show 1 ≤ _ from hne.ncard_pos hd)

theorem padding_group (hs : S.Width q s) [Finite M] {D : Set M} (hne : D.Nonempty) :
    h (S.group q M).part (S.box q D) ≤
      ENNReal.ofReal (s * Real.log (Nat.card M / (D.ncard : ℝ))) := by
  have hd : 0 < (D.ncard : ℝ) := by exact_mod_cast hne.ncard_pos
  rw [part_group]
  refine hs.padding (Set.toFinite _) (Set.toFinite _) hne ((one_le_div hd).mpr ?_) ?_
  · exact_mod_cast Set.ncard_le_card D
  · rw [div_mul_cancel₀ _ hd.ne']
    exact_mod_cast Set.ncard_le_card _

end

variable {P : Probe.{0}} {B : P.Stone} {S T q : B.Privacy} {s : ℝ}

theorem shrink_ibox (hs : S.Width q s) (n k : ℕ) :
    h (S.ibox q n) (S.ibox q k) ≤ ENNReal.ofReal (s * Real.log (1 + n / (k+1 : ℝ))) := by
  have hh := h_add_le_sub (S.ibox q n) (S.ibox q k)
  rw [ibox_sub_ibox, ← Part.bot_eq_zero, hs.h_ibox, hs.h_ibox] at hh
  refine arith _ _ _ _ _ hs.nonneg ?_ ?_ ?_ ?_ hh
  · exact le_add_of_nonneg_left (by positivity)
  · simp
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul, Nat.cast_add]; exact (by ring : _ = _).le

theorem shrink_mbox (hs : S.Width q s) (m n k : ℕ) :
    h (S.mbox q m n) (S.mbox q m k) ≤ ENNReal.ofReal (s * Real.log (1 + n / (k+1 : ℝ))) := by
  rw [← image_ibox, ← image_ibox]
  exact (h_image_le ..).trans (hs.shrink_ibox n k)

theorem shrink_ibox_mod (hs : S.Width T s) (ht : q ≤ T) (n k : ℕ) :
    h (S.ibox q n) (S.ibox q k + (T.group q ℤ).part)
      ≤ ENNReal.ofReal (s * Real.log (1 + n / (k+1 : ℝ))) := by
  rw [h_box_add_group S ht]; exact hs.shrink_ibox n k

theorem shrink_mbox_mod (hs : S.Width T s) (ht : q ≤ T) (m n k : ℕ) :
    h (S.mbox q m n) (S.mbox q m k + (T.group q (ZMod m)).part)
      ≤ ENNReal.ofReal (s * Real.log (1 + n / (k+1 : ℝ))) := by
  rw [h_box_add_group S ht]; exact hs.shrink_mbox m n k

end BSD.Probe.Stone.Privacy.Width

end OAI.NumberTheory.BirchSwinnertonDyer
