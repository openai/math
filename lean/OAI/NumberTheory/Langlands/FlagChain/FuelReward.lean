module

public import OAI.NumberTheory.Langlands.FuelChain

/-!
Chain reward is the result of testing in the profit at chain cuts.
Its shortfall from fuel has a nonnegative integrand residual.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FlagChain

open MeasureTheory
open scoped ENNReal

variable {L : Type*} [CompleteLattice L]
variable {n : ℕ} (C : FlagChain L n) (d : L → ℝ) (s : Fin n → ℝ)

theorem exists_cross {s : Fin n → ℝ} (hs : Antitone s) (t : ℝ) :
    ∃ k : Fin (n+1), ∀ i, t ≤ s i ↔ i.succ ≤ k := by
  refine ⟨(Finset.univ.filter (fun i => t ≤ s i)).sup Fin.succ, fun i => ⟨fun h =>
    Finset.le_sup (by simpa), fun h => ?_⟩⟩
  by_contra hi
  refine (show ¬ i.succ ≤ i.castSucc from Nat.not_succ_le_self _) (h.trans ?_)
  exact Finset.sup_le (fun j hj =>
    show j < i from lt_of_not_ge fun hij => hi ((Finset.mem_filter.mp hj).2.trans (hs hij)))

theorem sum_cross {s : Fin n → ℝ} {t} {k}
    (hk : ∀ i, t ≤ s i ↔ i.succ ≤ k) :
    ∑ i, (if t ≤ s i then d (C.hi i) - d (C.lo i) else 0) =
      d (C.cut k) - d ⊥ := by
  have h := sum_sub_succ (fun j => d (C.cut (min j k)))
  rw [min_eq_right (Fin.le_last k), min_eq_left (Fin.zero_le k), cut_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hk]
  split
  · next h => rw [min_eq_left h, min_eq_left (le_of_lt (show i.castSucc < k from h))]; rfl
  · next h =>
      rw [min_eq_right (le_of_not_ge h), min_eq_right
        (le_of_not_gt (show ¬ i.castSucc < k from h)), sub_self]

variable [Ranked L]

def pulses (t : ℝ) : ℝ :=
  ∑ i, fuelPulse (s i) (d (C.hi i) - d (C.lo i)) (C.mass i) t

theorem integrable_pulses : Integrable (C.pulses d s) :=
  integrable_finsetSum _ (fun _ _ => integrable_fuelPulse ..)

theorem measurable_pulses : Measurable (C.pulses d s) :=
  Finset.measurable_fun_sum _ (fun _ _ => measurable_fuelPulse ..)

theorem integral_pulses :
    2 * (∫ t, C.pulses d s t) = C.reward d s := by
  unfold pulses reward readout normSq
  rw [integral_finsetSum _ (fun _ _ => integrable_fuelPulse ..), Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [integral_fuelPulse, mul_assoc]

variable {s}

theorem pulses_cross {t} {k} (hk : ∀ i, t ≤ s i ↔ i.succ ≤ k) :
    C.pulses d s t =
      (d (C.cut k) - t * rk (C.cut k) - (d ⊥ - t * rk (⊥ : L))) -
      (if t ≤ 0 then d ⊤ - t * rk (⊤ : L) - (d ⊥ - t * rk (⊥ : L)) else 0) := by
  have h (i) : d (C.hi i) - d (C.lo i) - t * C.mass i =
    (d (C.hi i) - t * rk (C.hi i)) - (d (C.lo i) - t * rk (C.lo i)) := by
      unfold mass; ring
  simp only [pulses, fuelPulse, h, Finset.sum_sub_distrib]
  rw [C.sum_cross (fun x => d x - t * rk x) hk]
  congr 1
  split
  · exact C.sum_sub (fun x => d x - t * rk x)
  · simp

def residual (p : L → Prop) (d : L → ℝ) (s : Fin n → ℝ) (t : ℝ) : ℝ :=
  fuelKernel p d t - C.pulses d s t

variable [CutOK L] {d} {p : L → Prop} (h : IsRaw p d)

include h

theorem measurable_residual (s) : Measurable (C.residual p d s) :=
  h.measurable_kernel.sub (C.measurable_pulses ..)

theorem residual_cross {t} {k} (hk : ∀ i, t ≤ s i ↔ i.succ ≤ k) :
    C.residual p d s t = rawProfit p d t - (d (C.cut k) - t * rk (C.cut k)) := by
  rw [residual, pulses_cross C d hk, fuelKernel, h.zero, rk_bot, mul_zero,
    sub_zero, sub_zero, sub_zero]
  ring

variable (hc : ∀ k, p (C.cut k)) (hs : Antitone s)

include hc hs

theorem residual_nonneg (t) : 0 ≤ C.residual p d s t := by
  obtain ⟨k, hk⟩ := exists_cross hs t
  rw [C.residual_cross h hk]
  exact sub_nonneg.mpr (h.net_le (hc _) _)

theorem fuel_eq_reward_add :
    (fuel p d : EReal) = (C.reward d s : EReal) +
      ↑(2 * ∫⁻ t, ENNReal.ofReal (C.residual p d s t) : ℝ≥0∞) := by
  rw [← integral_pulses]
  exact h.fuel_eq_add (C.integrable_pulses ..) (C.measurable_residual h s)
    (C.residual_nonneg h hc hs) (fun _ => by rw [residual, add_sub_cancel])

theorem reward_le_fuel : (C.reward d s : EReal) ≤ ↑(fuel p d) := by
  rw [C.fuel_eq_reward_add h hc hs]
  exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)

omit hs hc h [CutOK L] in
theorem reward_add_bonus (d s) :
    C.reward (fun x => d x + C.bonus s x) s = 2 * C.readout d s + C.normSq s := by
  rw [reward, add_readout, readout_bonus]
  ring

omit h hc

private theorem fuel_bonus_all_le :
    (fuel (fun _ => True) (C.bonus s) : EReal) ≤ (C.normSq s : EReal) := by
  have h : GoodRaw (fun _ : L => True) (fun _ => 0) :=
    ⟨⟨trivial, trivial, rfl, ⟨0, fun _ _ => le_rfl⟩⟩, fun _ _ => trivial,
      fun _ _ => trivial, fun _ _ => le_rfl⟩
  have hc : ∀ k, (fun _ => True) (C.cut k) := fun _ => trivial
  have z : C.chainFuel (fun _ => True) (fun _ => 0) = 0 := by
    rw [chainFuel_eq]
    exact Finset.sum_eq_zero fun i _ => (C.goodRaw_cell h hc i).toIsRaw.fuel_zero (sub_self _)
      (fun _ _ => (sub_self _).le)
  simpa [readout, z] using C.fuel_add_bonus_le h hc hs

theorem fuel_bonus_le (hb : p ⊥) (ht : p ⊤) :
    (fuel p (C.bonus s) : EReal) ≤ (C.normSq s : EReal) := by
  have h := C.isRaw_bonus s hb ht
  have h' := C.isRaw_bonus s (p := fun _ => True) trivial trivial
  refine le_trans ?_ (C.fuel_bonus_all_le hs)
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (fuel_le (fun _ => h.profit_le (fun _ _ => h'.net_le trivial _)) le_rfl)

theorem fuel_bonus_lt_top (hb : p ⊥) (ht : p ⊤) :
    fuel p (C.bonus s) < ⊤ := by
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_top]
  exact (C.fuel_bonus_le hs hb ht).trans_lt (EReal.coe_lt_top _)

include hc

theorem fuel_bonus : (fuel p (C.bonus s) : EReal) = (C.normSq s : EReal) := by
  have hb : p ⊥ := C.cut_zero ▸ hc 0
  have ht : p ⊤ := C.cut_last ▸ hc _
  apply le_antisymm (C.fuel_bonus_le hs hb ht)
  have := C.reward_le_fuel (C.isRaw_bonus s hb ht) hc hs
  rwa [reward, readout_bonus, two_mul, add_sub_cancel_right] at this

end OAI.NumberTheory.Langlands.FlagChain
