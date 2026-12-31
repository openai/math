module

public import OAI.NumberTheory.Langlands.Degree.HNMean
public import OAI.NumberTheory.Langlands.ScoreAlgebra
public import OAI.NumberTheory.Langlands.Degree.EnergyAPI
public import OAI.NumberTheory.Langlands.DegreeFuel
public import OAI.NumberTheory.Langlands.Degree.HNAlgebra
public import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Energy as positive and negative profit integrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

/-- Positive profit integral. -/
def gainEnergy : ℝ≥0∞ :=
  2 * ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (D.profit t)

/-- Negative profit integral. -/
def lossEnergy : ℝ≥0∞ :=
  2 * ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (D.loss t)

theorem loss_nonneg (t) : 0 ≤ D.loss t := by
  simpa [neg_mul,loss] using sub_nonneg.mpr (D.total_sub_le_profit (-t))

theorem loss_continuous : Continuous D.loss :=
  (D.profit_continuous.comp continuous_neg).sub (by fun_prop)

theorem energy_split : D.energy = D.gainEnergy + D.lossEnergy := by
  rw [energy_eq_fuel, fuel, gainEnergy, lossEnergy,
    ← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))), compl_Ioi, ← mul_add]
  congr 1
  congr 1
  · rw [← restrict_Ioi_eq_restrict_Ici]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [fuelKernel, ite_eq_right ht.not_ge, sub_zero, D.rawProfit_eq]
  · have p : Neg.neg ⁻¹' Iic (0:ℝ) = Ici 0 := by ext; simp
    have m : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      ⟨measurable_neg, by simpa using Real.map_volume_mul_left (show (-1:ℝ) ≠ 0 by norm_num)⟩
    rw [← m.setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding, p]
    refine setLIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) => ?_
    rw [fuelKernel, ite_eq_left (neg_nonpos.mpr ht), D.rawProfit_eq,
      D.rawD_top, neg_mul, sub_neg_eq_add, loss]

theorem energy_integral : D.energy =
    2 * ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (D.profit t + D.loss t) := by
  rw [energy_split, gainEnergy,lossEnergy, ← mul_add, ← lintegral_add_left
    D.profit_continuous.measurable.ennreal_ofReal]
  congr 1
  exact lintegral_congr fun t => (ENNReal.ofReal_add (D.profit_nonneg t) (D.loss_nonneg t)).symm

theorem energy_pair : D.energy.toReal = D.hn.pair D.hn := by
  rw [energy_real,Score.pair_self_eq_integral]

theorem energy_add_flat (s : ℝ) (h : D.hn.L2) :
    (D + flat s).hn.L2 ∧
    (D + flat s).energy.toReal =
      D.energy.toReal + 2 * s * D.total + s ^ 2 * rk (⊤ : L) := by
  rw [energy_pair, D.energy_pair, D.hn_add_flat]
  refine ⟨h.addConst' _, ?_⟩
  rw [Score.addConst_eq_add, Score.add_pair_self h (Score.bounded_constant s).l2,
    Score.pair_constant,Score.mean_constant,Score.pair_constant,D.mean_hn]
  ring

theorem energy_smul (a : ℝ≥0) : (a • D).energy = (a : ℝ≥0∞) ^ 2 * D.energy := by
  rw [energy,hn_smul,(D.hn.realizes.scale a.coe_nonneg).law,
    lintegral_map (by fun_prop) (by fun_prop), energy,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow a.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

variable {K M : Type*} [CompleteLattice K] [Ranked K] [CutOK K]
  [CompleteLattice M] [Ranked M] [CutOK M]

theorem energy_le_sum (E : Degree K) (F : Degree M)
    (h : ∀ t, D.profit t + D.loss t ≤ E.profit t + E.loss t + (F.profit t + F.loss t)) :
    D.energy ≤ E.energy + F.energy := by
  have m : Continuous (fun t => E.profit t + E.loss t) := E.profit_continuous.add E.loss_continuous
  rw [energy_integral, E.energy_integral, F.energy_integral, ← mul_add,
    ← lintegral_add_left
      m.measurable.ennreal_ofReal]
  refine mul_le_mul' le_rfl (lintegral_mono fun t => ?_)
  exact (ENNReal.ofReal_le_ofReal (h t)).trans (ENNReal.ofReal_add_le)

omit [CutOK L] [CutOK K] in
theorem gainEnergy_le (E : Degree K) (h : ∀ t, D.profit t ≤ E.profit t) :
    D.gainEnergy ≤ E.gainEnergy :=
  mul_le_mul' le_rfl (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (h t))

omit [CutOK L] [CutOK K] in
theorem lossEnergy_le (E : Degree K) (h : ∀ t, D.loss t ≤ E.loss t) :
    D.lossEnergy ≤ E.lossEnergy :=
  mul_le_mul' le_rfl (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (h t))

theorem hn_l2_iff : D.hn.L2 ↔ D.gainEnergy < ⊤ ∧ D.lossEnergy < ⊤ := by
  rw [← energy_lt_top, energy_split, ENNReal.add_lt_top]

end Degree

end OAI.NumberTheory.Langlands
