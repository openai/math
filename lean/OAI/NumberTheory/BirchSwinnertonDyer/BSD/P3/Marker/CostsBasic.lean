module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Costs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker

open BSD.P2 Pole
open Real (log)
open Classical

namespace Ori

variable (u : Ori) (t : Qbar)

theorem basic_nonneg : 0 ≤ u.basic t :=
  smul_nonneg u.aperture_pos.le
    (add_nonneg (smul_nonneg (by norm_num) H_nonneg) (posPart_nonneg _))

theorem basic_pin : (u.basic t).IsPin := by
  intro z; simp [basic, isPin_H z]

theorem basic_width : (u.basic t).width = u.aperture * (100 + hgt t) := by
  simp [basic, hgt, mul_add]

theorem basic_inl (x) :
    u.basic t (.inl x) =
      u.aperture * ((if x.IsArch then 100 else 0) + (log (x.abs t))⁺) := by
  by_cases h : x.IsArch <;> simp [basic, growth_inl, H_inl, h, mul_add]

@[simp] theorem tiny_zero : u.tiny 0 = 0 := by simp [tiny]

theorem tiny_pin : (u.tiny t).IsPin := by
  intro z; unfold tiny; split <;> simp [isPin_H z]

theorem tiny_inl (x) :
    u.tiny t (.inl x) =
      u.aperture *
        if x.IsArch then min (100 + (log (x.abs t))⁺) (2 * x.abs t)
        else (log (x.abs t))⁺ := by
  by_cases h : x.IsArch <;> by_cases h' : t = 0
  all_goals simp [tiny, h', h, H_inl, growth_inl, Real.exp_log, AbsoluteValue.pos_iff]

theorem tiny_nonneg : 0 ≤ u.tiny t := by
  rintro (x|z)
  · rw [tiny_inl, zero_apply]
    refine mul_nonneg u.aperture_pos.le ?_
    split
    · exact le_min (add_nonneg (by norm_num) (posPart_nonneg _))
        (mul_nonneg (by norm_num) (x.abs.nonneg _))
    · exact posPart_nonneg _
  · rw [u.tiny_pin t z, zero_apply]

theorem tiny_le_basic : u.tiny t ≤ u.basic t := by
  rintro (x|z)
  · rw [tiny_inl, basic_inl]
    refine mul_le_mul_of_nonneg_left ?_ u.aperture_pos.le
    split
    · exact min_le_left ..
    · rw [zero_add]
  · rw [u.tiny_pin t z, u.basic_pin t z]

end Ori

variable (t s : Qbar)

theorem saving_pin : (saving t s).IsPin := by
  intro z; simp [saving]

theorem saving_nonneg : 0 ≤ saving t s := by
  intro x; simp only [zero_apply, saving, map₂_apply, negPart_apply]
  split <;> simp [negPart_nonneg]

theorem saving_inl (x) :
    saving t s (.inl x) =
      if ¬x.IsArch ∧ x.abs t ≤ 1 ∧ x.abs s ≤ 1 then -log (x.abs (t-s))
      else 0 := by
  simp only [saving, map₂_apply, add_apply, posPart_apply, negPart_apply, growth_inl]
  have hH : 0 ≤ H (.inl x) := H_nonneg _
  simp only [add_eq_zero_iff_of_nonneg (add_nonneg hH (posPart_nonneg _)) (posPart_nonneg _),
      add_eq_zero_iff_of_nonneg hH (posPart_nonneg _)]
  have h : H (.inl x) = 0 ↔ ¬x.IsArch := by simp [H_inl]
  simp only [h, posPart_eq_zero, Real.log_nonpos_iff (x.abs.nonneg _), and_assoc]
  split
  · next h =>
      apply negPart_eq_neg.mpr
      apply Real.log_nonpos (x.abs.nonneg _)
      rw [sub_eq_add_neg]
      exact (AbsPlace.nonarch h.1 t (-s)).trans
        (max_le h.2.1 (by simpa using h.2.2))
  · rfl

namespace Ori

variable (u : Ori) (t : Qbar) (I J : NonemptyInterval ℝ)

/-- Explicit sharp fee, defined on all intervals. -/
def sharp : Pole :=
  (100 * u.aperture) • H + ((I.fst - J.snd) • growth t ⊔ (I.snd - J.fst) • growth t)

theorem sharp_pin : (u.sharp t I J).IsPin := by
  intro z; simp [sharp, isPin_H z]

theorem le_sharp (i : ℝ) (hi : i ∈ I) (j : ℝ) (hj : j ∈ J) :
    (100 * u.aperture) • H + (i-j) • growth t ≤ u.sharp t I J := by
  intro x
  simp only [sharp, add_apply, smul_apply, sup_apply]
  apply add_le_add le_rfl
  rcases le_total (growth t x) 0 with h|h
  · exact le_sup_of_le_left (mul_le_mul_of_nonpos_right (sub_le_sub hi.1 hj.2) h)
  · exact le_sup_of_le_right (mul_le_mul_of_nonneg_right (sub_le_sub hi.2 hj.1) h)

theorem sharp_le_iff (p : Pole) :
    u.sharp t I J ≤ p ↔
      ∀ i ∈ I, ∀ j ∈ J, (100 * u.aperture) • H + (i-j) • growth t ≤ p := by
  constructor
  · exact fun h i hi j hj => le_trans (u.le_sharp t I J i hi j hj) h
  · rw [sharp, add_sup, sup_le_iff]
    intro h
    exact ⟨h _ ⟨le_rfl, I.fst_le_snd⟩ _ ⟨J.fst_le_snd, le_rfl⟩,
      h _ ⟨I.fst_le_snd, le_rfl⟩ _ ⟨le_rfl, J.fst_le_snd⟩⟩

end Ori

namespace Palette

variable {ι : Type*} [Fintype ι] (P : Palette Qbar ι)

/-- Local height + separation profile, least fee with `Box`. -/
def cost : Pole :=
  Finset.univ.sup' Finset.univ_nonempty (fun code : Option (ι ⊕ ι ⊕ (ι × ι)) =>
    match code with
    | none => 0
    | some (.inl i) => growth (P.center i)
    | some (.inr (.inl i)) => if P.band.fst = 0 then 0 else -growth (P.center i)
    | some (.inr (.inr ij)) => -growth (P.center ij.1 - P.center ij.2))

theorem cost_le_iff (p : Pole) : P.cost ≤ p ↔ P.Box p := by
  simp only [cost, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    exact ⟨h none, fun i => h (.some (.inl i)),
      fun i hi => by simpa [hi] using h (.some (.inr (.inl i))),
      fun i j _ => h (.some (.inr (.inr (i,j))))⟩
  · rintro h (_|i|i|⟨i,j⟩)
    · exact h.nonneg
    · exact h.high i
    · dsimp; split
      · exact h.nonneg
      · exact h.low i ‹_›
    · by_cases e : i = j
      · simpa [e] using h.nonneg
      · exact h.sep i j e

theorem box_cost : P.Box P.cost := (P.cost_le_iff _).mp le_rfl
theorem cost_nonneg : 0 ≤ P.cost := P.box_cost.nonneg

theorem cost_pin : P.cost.IsPin := by
  unfold cost
  apply Finset.sup'_induction
  · intro a ha b hb z
    simp [ha z, hb z]
  · rintro (_|i|i|⟨i,j⟩) _ z <;> simp
    split <;> simp

theorem cost_le (x : AbsPlace) {c : ℝ} (hc : 0 ≤ c)
    (hi : ∀ i, log (x.abs (P.center i)) ≤ c)
    (lo : ∀ i, P.band.fst ≠ 0 → -log (x.abs (P.center i)) ≤ c)
    (sep : ∀ i j, i ≠ j → -log (x.abs (P.center i - P.center j)) ≤ c) :
    P.cost (.inl x) ≤ c := by
  unfold cost
  refine Finset.sup'_induction (p := fun p : Pole => p (.inl x) ≤ c) _ _ ?_ ?_
  · exact fun a ha b hb => sup_le ha hb
  · rintro (_|i|i|⟨i,j⟩) _
    · exact hc
    · simpa [growth_inl] using hi i
    · dsimp; split
      · exact hc
      · next h => simpa [growth_inl] using lo i h
    · by_cases h : i = j
      · simpa [h] using hc
      · simpa [growth_inl] using sep i j h

end Palette
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
