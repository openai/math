module

public import OAI.NumberTheory.BSD.MRP.Catalyst.Attains
import OAI.NumberTheory.BSD.MRP.Catalyst.Augment

/-!
# Approximate catalysts by iteration

Inside a single factor category, the binary improvement step makes any
sustained deficit impossible. After getting a near-optimal normalized rank,
tensor once more to adjust the total spectator volume to near 1.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.MRP.Catalyst
open ShaFiniteness Stage Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] [C.TensorVol]
variable {W X Z : C.Obj}

/-- Volume approximation from one small object: tensor powers then copies. -/
theorem vol_dense (hsmall : ∃ X : C.Obj, 0 < X.vol ∧ X.vol < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∃ Y : C.Obj, a ≤ Y.vol ∧ Y.vol < b := by
  obtain ⟨X, hpos, hlt⟩ := hsmall
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hb) hlt
  have powers (k : ℕ) : ∃ Y : C.Obj, Y.vol = X.vol ^ k := by
    induction k with
    | zero => exact ⟨C.unit, by simp⟩
    | succ k ih =>
      obtain ⟨Y, hY⟩ := ih
      exact ⟨Y ⊗ₒ X, by rw [TensorVol.vol_tens, hY, pow_succ]⟩
  obtain ⟨Y, hY⟩ := powers n
  rw [← hY] at hn
  have hy : 0 < Y.vol := hY.symm ▸ pow_pos hpos _
  refine ⟨C.pi (fun _ : Fin ⌈a / Y.vol⌉₊ => Y), ?_⟩
  rw [vol_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨(div_le_iff₀ hy).mp (Nat.le_ceil _), ?_⟩
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ha hy.le)) hy
  rw [add_mul, div_mul_cancel₀ _ hy.ne', one_mul] at h
  exact h.trans (add_lt_of_lt_sub_left hn)

/-- An increasing sequence whose increment is at least proportional to
the square of its deficit cannot have a persistent positive deficit.
Packaged as a statement on sets (think: all attainable values). -/
private theorem approach (S : Set ℝ) (p q d : ℝ) (hd : 0 < d) (hne : S.Nonempty)
    (step : ∀ r ∈ S, r + (p-r) * (q-r) / d ∈ S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r ∈ S, min p q - ε ≤ r := by
  by_contra! bad
  have hb : BddAbove S := ⟨_, fun _ h => (bad _ h).le⟩
  have hsup : sSup S - ε * ε / d < sSup S :=
    sub_lt_self _ (div_pos (mul_pos he he) hd)
  obtain ⟨r, hr, h⟩ := exists_lt_of_lt_csSup hne hsup
  have ⟨hp, hq⟩ := lt_min_iff.mp (lt_sub_iff_add_lt.mp (bad r hr))
  have h' : ε * ε / d ≤ (p-r) * (q-r) / d := by
    have hpr : ε ≤ p-r := (lt_sub_iff_add_lt'.mpr hp).le
    have hqr : ε ≤ q-r := (lt_sub_iff_add_lt'.mpr hq).le
    exact div_le_div_of_nonneg_right
      (mul_le_mul hpr hqr he.le (he.le.trans hpr)) hd.le
  exact (sub_lt_iff_lt_add.mp h).not_ge
    ((add_le_add le_rfl h').trans (le_csSup hb (step _ hr)))

private def scores (f : W ⟶ₒ X) (g : X ⟶ₒ Z) : Set ℝ :=
  {r | ∃ B : C.Obj, 0 < B.vol ∧ Attains (f ⊗ₕ B.id) (g ⊗ₕ B.id) (r * B.vol)}

variable [C.TensorFlat]

private theorem grow {f : W ⟶ₒ X} {g : X ⟶ₒ Z} {r : ℝ} (h : Attains f g r) :
    let D := X ⊗ₒ (C.unit ×ₒ C.unit)
    Attains (f ⊗ₕ D.id) (g ⊗ₕ D.id)
      (2 * (r * X.vol) + (f.rk - r) * (g.rk - r)) := by
  obtain ⟨t,rfl⟩ := h
  apply Attains.assoc
  apply Attains.braid
  have ha := augment (BitPair.copies C.unit) f t g
  simp only [vol_prod, TensorVol.vol_unit, one_add_one_eq_two,
    div_self (by norm_num : (2:ℝ) ≠ 0), one_mul] at ha
  exact ⟨_, ha⟩

private theorem scores_step {f : W ⟶ₒ X} {g : X ⟶ₒ Z} {r : ℝ}
    (hx : 0 < X.vol) (hr : r ∈ scores f g) :
    r + (f.rk - r) * (g.rk - r) / (2 * X.vol) ∈ scores f g := by
  obtain ⟨B,hB,h⟩ := hr
  refine ⟨B ⊗ₒ (X ⊗ₒ B) ⊗ₒ (C.unit ×ₒ C.unit), ?_, ?_⟩
  · simp only [TensorVol.vol_tens, vol_prod, TensorVol.vol_unit]
    positivity
  · convert (grow h).assoc using 1
    simp only [TensorVol.vol_tens, vol_prod, TensorVol.vol_unit, Hom.rk_tens, Hom.rk_id]
    field_simp
    ring

private theorem high_score (f : W ⟶ₒ X) (g : X ⟶ₒ Z) {ε : ℝ} (he : 0 < ε) :
    ∃ r ∈ scores f g, min f.rk g.rk - ε ≤ r := by
  have hz : 0 ∈ scores f g :=
    ⟨C.unit, by rw [TensorVol.vol_unit]; exact zero_lt_one,
      by rw [zero_mul]; exact Attains.zero ..⟩
  by_cases hx : 0 < X.vol
  · exact approach _ _ _ _ (mul_pos zero_lt_two hx) ⟨_,hz⟩
      (fun _ => scores_step hx) he
  · have h : min f.rk g.rk ≤ 0 :=
      (min_le_left _ _).trans (f.rk_le_tgt.trans (not_lt.mp hx))
    exact ⟨_, hz, sub_nonpos.mpr (h.trans he.le)⟩

/-- An approximate-catalyst theorem for a single stage with a small object. -/
theorem approx (hsmall : ∃ X : C.Obj, 0 < X.vol ∧ X.vol < 1)
    (f : W ⟶ₒ X) (g : X ⟶ₒ Z) {ε : ℝ} (he : 0 < ε) :
    ∃ B : C.Obj, 1 ≤ B.vol ∧ B.vol ≤ 1 + ε ∧ ∃ t : X ⊗ₒ B ⟶ₒ X ⊗ₒ B,
      (min f.rk g.rk - ε) * B.vol ≤ (g ⊗ₕ B.id ∘ₒ t ∘ₒ f ⊗ₕ B.id).rk := by
  obtain ⟨r, ⟨B,hB,h⟩, hr⟩ := high_score f g he
  have ha : 0 ≤ 1 / B.vol := div_nonneg zero_le_one hB.le
  have hb : 1 / B.vol < (1 + ε) / B.vol :=
    (div_lt_div_iff_of_pos_right hB).mpr (lt_add_of_pos_right _ he)
  obtain ⟨D, hD, hD'⟩ := vol_dense hsmall ha hb
  obtain ⟨t, ht⟩ := (h.tensRight D).assoc
  refine ⟨B ⊗ₒ D, ?_, ?_, t, ?_⟩
  · rw [TensorVol.vol_tens, mul_comm]
    exact (div_le_iff₀ hB).mp hD
  · rw [TensorVol.vol_tens, mul_comm]
    exact (le_div_iff₀ hB).mp hD'.le
  · rw [ht, mul_assoc, ← TensorVol.vol_tens]
    exact mul_le_mul_of_nonneg_right hr (vol_nonneg _)

end OAI.NumberTheory.BSD.MRP.Catalyst
