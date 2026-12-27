module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-! Uncoloured time cells and bounds. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Pole

lemma exists_bound (p : Pole) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |p x| ≤ B := by
  obtain ⟨B,h⟩ := ((p.finite_range.image abs).insert 0).bddAbove
  exact ⟨B, h (Set.mem_insert _ _), fun x => h (Set.mem_insert_of_mem _ ⟨_, ⟨x, rfl⟩, rfl⟩)⟩

lemma exists_timeBound (p : Pole) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : TimeAxis, p (.inr z) ≠ 0 → |z.t| < B := by
  induction p using induction with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | cell c r =>
    cases c with
    | place => exact ⟨0, le_rfl, by simp⟩
    | time t =>
      refine ⟨|t.a|+|t.b|+1, by positivity, ?_⟩
      intro z hz
      have h : z ∈ t.set := by_contra fun hn => hz (by simp [hn])
      have ha := abs_le.mp (le_refl |t.a|)
      have hb := abs_le.mp (le_refl |t.b|)
      exact abs_lt.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
  | add p q hp hq =>
    obtain ⟨B,hB,hp⟩ := hp
    obtain ⟨C,_,hq⟩ := hq
    refine ⟨max B C, hB.trans (le_max_left ..), ?_⟩
    intro z hz
    by_cases h : p (.inr z) = 0
    · exact lt_max_of_lt_right (hq z (by simpa [h] using hz))
    · exact lt_max_of_lt_left (hp z h)

/-- Unit depth on the time band, all colours. -/
def band (a b : ℝ) : Pole :=
  ofFun (Sum.elim (0 : AbsPlace → ℝ) (fun z : TimeAxis => if z.t ∈ Set.Ico a b then 1 else 0))

lemma band_of_ge {a b} (h : b ≤ a) : band a b = 0 := by
  apply ofFun_eq
  rintro (x|z)
  · rfl
  · simp [Set.Ico_eq_empty_of_le h]

private lemma band_sum_aux (F : Level) {a b : ℝ} (h : a < b) :
    ∀ x, (∑ᶠ g : F.G, TimeCell.pole ⟨F, g, a, b, h⟩) x =
      Sum.elim (0 : AbsPlace → ℝ) (fun z : TimeAxis => if z.t ∈ Set.Ico a b then 1 else 0) x := by
  classical
  let := Fintype.ofFinite F.G
  rw [finsum_eq_sum_of_fintype]
  rintro (x|z)
  · simp
  · rw [sum_apply, Finset.sum_eq_single (F.res z.g)]
    · simp [TimeCell.pole_inr, TimeCell.mem_set]
    · intro g _ hn
      simp [TimeCell.pole_inr, TimeCell.mem_set, Ne.symm hn]
    · simp

lemma band_eq_sum (F : Level) {a b : ℝ} (h : a < b) :
    band a b = ∑ᶠ g : F.G, TimeCell.pole ⟨F, g, a, b, h⟩ :=
  ofFun_eq _ (band_sum_aux F h)

lemma band_apply (a b) (x) :
    band a b x = Sum.elim (0 : AbsPlace → ℝ) (fun z : TimeAxis => if z.t ∈ Set.Ico a b then 1 else 0) x := by
  rcases le_or_gt b a with h|h
  · rw [band_of_ge h]
    cases x <;> simp [Set.Ico_eq_empty_of_le h]
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  rw [band_eq_sum F h]
  exact band_sum_aux F h x

@[simp] lemma width_band (a b) : (band a b).width = (b-a)⁺ := by
  rcases le_or_gt b a with h|h
  · rw [band_of_ge h, width_zero, posPart_eq_zero.mpr (sub_nonpos.mpr h)]
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  let := Fintype.ofFinite F.G
  rw [band_eq_sum F h, finsum_eq_sum_of_fintype,
     posPart_eq_self.mpr (sub_nonneg.mpr h.le)]
  simp [TimeCell.mass, TimeCell.dur, ← Nat.card_eq_fintype_card, F.card_G]
  exact mul_div_cancel₀ _ (by exact_mod_cast F.degree_pos.ne')

@[simp] lemma band_inl (a b x) : band a b (.inl x) = 0 := band_apply a b (.inl x)
lemma band_inr (a b z) :
    band a b (.inr z) = if z.t ∈ Set.Ico a b then 1 else 0 := band_apply a b (.inr z)
lemma band_nonneg (a b) : 0 ≤ band a b := by
  rintro (x|z)
  · simp
  · rw [zero_apply, band_inr]; split <;> simp

@[simp] lemma isAnchor_band (a b) : (band a b).IsAnchor := band_inl a b

@[simp] lemma atLevel_band (a b F) : (band a b).AtLevel F where
  place _ _ _ := by simp
  time _ _ h := by
    have ht := congrArg TimeType.t h
    simp only [Level.resTime_t] at ht
    simp [band_inr, ht]

end Pole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
