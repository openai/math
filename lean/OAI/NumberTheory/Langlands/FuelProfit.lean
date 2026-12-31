module

public import OAI.NumberTheory.Langlands.FuelDefs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-!
Basic profit (call) and put inequalities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IsRaw

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p : L → Prop} {d : L → ℝ} (h : IsRaw p d)

include h

theorem net_le {x} (hx : p x) (t : ℝ) : d x - t * rk x ≤ rawProfit p d t := by
  refine le_ciSup (f := fun x : Subtype p => d x - t * rk (x : L)) ?_ ⟨x, hx⟩
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨C + |t| * rk (⊤ : L), ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  change d y - t * rk y ≤ _
  linarith [hC y hy, mul_le_mul (neg_le_abs t)
    (rk_mono (le_top (a := y))) (rk_nonneg y) (abs_nonneg t)]

omit [CutOK L] in
theorem profit_le {t b} (hb : ∀ x, p x → d x - t * rk x ≤ b) :
    rawProfit p d t ≤ b :=
  have : Nonempty (Subtype p) := ⟨⟨⊥, h.bot⟩⟩
  ciSup_le fun x => hb x x.2

theorem profit_nonneg (t) : 0 ≤ rawProfit p d t := by
  simpa [h.zero] using h.net_le h.bot t

theorem put_nonneg (t) : 0 ≤ rawPut p d t :=
  sub_nonneg.mpr (h.net_le h.top t)

theorem profit_anti : Antitone (rawProfit p d) :=
  fun _ _ e => h.profit_le fun x hx =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right e (rk_nonneg x)) _).trans (h.net_le hx _)

theorem put_mono : Monotone (rawPut p d) := by
  intro s t e
  unfold rawPut
  rw [sub_le_iff_le_add]
  exact h.profit_le fun x hx => by
    linarith [h.net_le hx t, mul_nonneg (sub_nonneg.mpr e)
      (sub_nonneg.mpr (rk_mono (le_top (a := x))))]

theorem profit_lipschitz (s t) : |rawProfit p d s - rawProfit p d t| ≤ rk (⊤ : L) * |s-t| := by
  wlog e : t ≤ s
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this h t s (le_of_not_ge e)
  have := h.put_mono e
  rw [abs_of_nonpos (sub_nonpos.mpr (h.profit_anti e)), abs_of_nonneg (sub_nonneg.mpr e)]
  unfold rawPut at this
  linarith

theorem put_lipschitz (s t) : |rawPut p d s - rawPut p d t| ≤ rk (⊤ : L) * |s-t| := by
  wlog e : t ≤ s
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this h t s (le_of_not_ge e)
  rw [abs_of_nonneg (sub_nonneg.mpr (h.put_mono e)), abs_of_nonneg (sub_nonneg.mpr e)]
  unfold rawPut
  linarith [h.profit_anti e]

theorem continuous_profit : Continuous (rawProfit p d) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, rk_nonneg (⊤ : L)⟩)
    (by simp only [Real.dist_eq]; exact h.profit_lipschitz)).continuous

theorem continuous_put : Continuous (rawPut p d) :=
  h.continuous_profit.sub (continuous_const.sub (continuous_id'.mul continuous_const))

theorem measurable_kernel : Measurable (fuelKernel p d) :=
  h.continuous_profit.measurable.sub (Measurable.ite measurableSet_Iic
    (continuous_const.sub (continuous_id'.mul continuous_const)).measurable measurable_const)

omit h [CutOK L] in
theorem kernel_pos {t} (e : 0 < t) : fuelKernel p d t = rawProfit p d t := by
  simp [fuelKernel, e.not_ge]

omit h [CutOK L] in
theorem kernel_neg {t} (e : t ≤ 0) : fuelKernel p d t = rawPut p d t := by
  simp [fuelKernel, rawPut, e]

theorem kernel_nonneg (t) : 0 ≤ fuelKernel p d t := by
  rcases le_or_gt t 0 with e|e
  · rw [kernel_neg e]
    exact h.put_nonneg _
  · rw [kernel_pos e]
    exact h.profit_nonneg _

theorem locallyIntegrable_kernel : LocallyIntegrable (fuelKernel p d) := by
  refine h.continuous_profit.locallyIntegrable.sub ?_
  exact ((continuous_const.sub (continuous_id'.mul continuous_const)).locallyIntegrable.indicator
    measurableSet_Iic)

end OAI.NumberTheory.Langlands.IsRaw

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable {p : L → Prop} {d e : L → ℝ}

theorem rawProfit_congr (h : ∀ x, p x → d x = e x) :
    rawProfit p d = rawProfit p e := by
  unfold rawProfit
  funext t
  exact iSup_congr (fun x => by rw [h x x.2])

theorem fuel_congr (ht : p ⊤) (h : ∀ x, p x → d x = e x) :
    fuel p d = fuel p e := by
  simp_rw [fuel, fuelKernel, rawProfit_congr h, h _ ht]

end OAI.NumberTheory.Langlands
