module

public import OAI.NumberTheory.Langlands.FlagChain.FuelReward
import Mathlib.MeasureTheory.Group.LIntegral

/-!
Exact chain tangent formula. After subtracting chain reward, the
residual integrand pays for a cell kernel near each traveling slope.
The opposite bound is grading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FlagChain

open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p : L → Prop} {d : L → ℝ} {n : ℕ}
variable (C : FlagChain L n) {s : Fin n → ℝ}

private theorem cellKernel_le (h : IsRaw p d) (hc : ∀ k, p (C.cut k))
    (i) {t} (hlo : ∀ j < i, t ≤ s j) (hhi : ∀ j, i < j → s j < t) :
    fuelKernel (cellP p (C.le i)) (cellD d (C.le i)) (t - s i) ≤
      C.residual p (fun x => d x + C.bonus s x) s t := by
  let e x := d x + C.bonus s x
  have he := C.isRaw_add_bonus s h
  have b (x : C.Cell i) :
      cellD d (C.le i) x - (t - s i) * rk x =
      e x.val - t * rk x.val - (e (C.lo i) - t * rk (C.lo i)) := by
    rw [cellD]
    unfold e
    have := C.bonus_slice s i x
    rw [RankIcc.rk_eq] at *
    linarith
  have cell := h.cell (C.le i) (hc _) (hc _)
  have le :
      rawProfit (cellP p (C.le i)) (cellD d (C.le i)) (t - s i) ≤
      rawProfit p e t - (e (C.lo i) - t * rk (C.lo i)) := by
    exact cell.profit_le (fun x hx => by rw [b]; exact sub_le_sub_right (he.net_le hx _) _)
  by_cases ht : t ≤ s i
  · have hk : ∀ j, t ≤ s j ↔ j.succ ≤ i.succ := by
      intro j
      rw [Fin.succ_le_succ_iff]
      rcases lt_trichotomy j i with h|rfl|h
      · exact iff_of_true (hlo j h) h.le
      · exact iff_of_true ht le_rfl
      · exact iff_of_false (hhi j h).not_ge h.not_ge
    rw [C.residual_cross he hk, fuelKernel, ite_eq_left (sub_nonpos.mpr ht), b, RankIcc.val_top]
    refine (sub_le_sub_right le _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact le_rfl
  · have hk : ∀ j, t ≤ s j ↔ j.succ ≤ i.castSucc := by
      intro j
      change _ ↔ j < i
      rcases lt_trichotomy j i with h|rfl|h
      · exact iff_of_true (hlo j h) h
      · exact iff_of_false ht (lt_irrefl _)
      · exact iff_of_false (hhi j h).not_ge h.not_gt
    rw [C.residual_cross he hk, fuelKernel, ite_eq_right (mt sub_nonpos.mp ht), sub_zero]
    exact le

private def windowBill (p : L → Prop) (d : L → ℝ) (w : ℝ) : ℝ≥0∞ :=
  2 * ∑ i, ∫⁻ t in Icc (-w) w, ENNReal.ofReal
    (fuelKernel (cellP p (C.le i)) (cellD d (C.le i)) t)

private theorem bill_le (h : IsRaw p d) (hc : ∀ k, p (C.cut k))
    (w : ℝ) (gap : ∀ i j, i < j → 2*w < s i - s j) :
    C.windowBill p d w ≤
    2 * ∫⁻ t, ENNReal.ofReal (C.residual p (fun x => d x + C.bonus s x) s t) := by
  let f i := (Icc (-w) w).indicator fun t =>
    ENNReal.ofReal (fuelKernel (cellP p (C.le i)) (cellD d (C.le i)) t)
  unfold windowBill
  simp_rw [← lintegral_indicator measurableSet_Icc]
  change 2 * ∑ i, ∫⁻ t, f i t ≤ _
  have hf (i) : Measurable (fun t => f i (t - s i)) :=
    ((h.cell (C.le i) (hc _) (hc _)).measurable_kernel.ennreal_ofReal.indicator
      measurableSet_Icc).comp (measurable_id.sub_const _)
  simp_rw [show ∀ i, (∫⁻ t, f i t) = ∫⁻ t, f i (t - s i) from
    fun i => (lintegral_sub_right_eq_self ..).symm]
  rw [← lintegral_finsetSum _ (fun i _ => hf i)]
  refine mul_le_mul_right (lintegral_mono fun t => ?_) _
  by_cases h' : ∃ i, t - s i ∈ Icc (-w) w
  · obtain ⟨i, hi⟩ := h'
    have disj (j) (hne : j ≠ i) : t - s j ∉ Icc (-w) w := by
      intro hj
      rcases lt_or_gt_of_ne hne with e|e
      · linarith [gap j i e, hi.2, hj.1]
      · linarith [gap i j e, hi.1, hj.2]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hne => indicator_of_notMem (disj j hne) _)]
    rw [indicator_of_mem hi]
    exact ENNReal.ofReal_le_ofReal (C.cellKernel_le h hc i
      (fun j hj => by linarith [gap j i hj, hi.1, hi.2])
      (fun j hj => by linarith [gap i j hj, hi.1, hi.2]))
  · rw [Finset.sum_eq_zero (fun i _ => indicator_of_notMem
      (show t - s i ∉ _ from fun hi => h' ⟨i, hi⟩) _)]
    exact bot_le

omit [CutOK L] in
private theorem tendsto_bill (p : L → Prop) (d : L → ℝ) :
    Tendsto (fun m : ℕ => C.windowBill p d m) atTop (𝓝 (C.chainFuel p d)) := by
  unfold windowBill
  rw [chainFuel_eq]
  simp_rw [fuel]
  rw [← Finset.mul_sum]
  simp_rw [two_mul]
  suffices H : _ by exact Tendsto.add H H
  all_goals
    refine tendsto_finsetSum _ fun i _ => ?_
    have hm : Monotone (fun m : ℕ => Icc (-(m : ℝ)) m) :=
      fun _ _ h => Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
    have hu : (⋃ m : ℕ, Icc (-(m : ℝ)) m) = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨m, hm⟩ := exists_nat_gt |x|
      exact mem_iUnion.mpr ⟨m, abs_le.mp hm.le⟩
    rw [← setLIntegral_univ, ← hu, setLIntegral_iUnion_of_directed _ hm.directed_le]
    exact tendsto_atTop_iSup (fun _ _ h => lintegral_mono_set (hm h))

variable (h : GoodRaw p d) (hc : ∀ k, p (C.cut k))

include h hc

theorem fuel_tangent_gaps {ι : Type*} {s : ι → Fin n → ℝ} {l : Filter ι}
    (gap : ∀ i j, i < j → Tendsto (fun a => s a i - s a j) l atTop) :
    Tendsto (fun a =>
      (fuel p (fun x => d x + C.bonus (s a) x) : EReal) -
      ↑(2 * C.readout d (s a) + C.normSq (s a) : ℝ))
    l (𝓝 ↑(C.chainFuel p d)) := by
  have hg (w : ℝ) : ∀ᶠ a in l, ∀ i j, i < j → w < s a i - s a j := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases e : i < j
    · exact ((gap i j e).eventually (eventually_gt_atTop w)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (e h).elim
  have hs : ∀ᶠ a in l, Antitone (s a) := by
    filter_upwards [hg 0] with a ha
    exact (show StrictAnti (s a) from fun i j e => sub_pos.mp (ha i j e)).antitone
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨m, hm⟩ := ((EReal.tendsto_coe_ennreal.mpr (C.tendsto_bill p d)).eventually
      (lt_mem_nhds hb)).exists
    filter_upwards [hs, hg (2*m)] with a ha hg
    rw [C.fuel_eq_reward_add (C.isRaw_add_bonus _ h.toIsRaw) hc ha,
      reward_add_bonus, EReal.add_sub_cancel_left]
    exact lt_of_lt_of_le hm (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (C.bill_le h.toIsRaw hc m hg))
  · intro b hb
    filter_upwards [hs] with a ha
    refine lt_of_le_of_lt ?_ hb
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    exact C.fuel_add_bonus_le h hc ha

/-- Exact fuel tangent at any strictly scored chain. -/
theorem fuel_tangent (hs : StrictAnti s) :
    Tendsto (fun a : ℝ =>
      (fuel p (fun x => d x + a * C.bonus s x) : EReal) -
      ↑(2 * a * C.readout d s + a^2 * C.normSq s : ℝ))
    atTop (𝓝 ↑(C.chainFuel p d)) := by
  have hg (i j) (hlt : i < j) : Tendsto (fun a : ℝ => a * s i - a * s j) atTop atTop := by
    simp_rw [← mul_sub]
    exact tendsto_id.atTop_mul_const' (sub_pos.mpr (hs hlt))
  simpa only [bonus_mul, readout_mul, normSq_mul, mul_assoc] using
    C.fuel_tangent_gaps h hc (s := fun a i => a * s i) hg

end OAI.NumberTheory.Langlands.FlagChain

namespace OAI.NumberTheory.Langlands.FlagChain

variable {n : ℕ}

/-- Unit gap scores, including unit at the last position. -/
def ramp (i : Fin n) : ℝ := ∑ j : Fin n, if i ≤ j then 1 else 0

theorem strictAnti_ramp : StrictAnti (ramp (n := n)) := by
  intro i j h
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ _, by simp [h.not_ge]⟩
  by_cases e : j ≤ k
  · rw [ite_eq_left e, ite_eq_left (h.le.trans e)]
  rw [ite_eq_right e]
  split <;> simp

variable {L : Type*} [CompleteLattice L] (C : FlagChain L n)

theorem readout_ramp (d : L → ℝ) (h : d ⊥ = 0) :
    C.readout d ramp = ∑ i, d (C.hi i) := by
  simp_rw [readout, ramp, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk : ∀ j, ramp i ≤ ramp j ↔ j.succ ≤ i.succ :=
    fun j => strictAnti_ramp.le_iff_ge.trans Fin.succ_le_succ_iff.symm
  simpa only [strictAnti_ramp.le_iff_ge, h, sub_zero, hi] using C.sum_cross d hk

theorem bonus_ramp [Ranked L] [CutOK L] (x : L) :
    C.bonus ramp x = ∑ i, rk (x ⊓ C.hi i) :=
  C.readout_ramp (fun y => rk (x ⊓ y)) (by simp)

end OAI.NumberTheory.Langlands.FlagChain
