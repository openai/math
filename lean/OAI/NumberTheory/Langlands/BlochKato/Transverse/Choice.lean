module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Approaching the integrated pointwise maximum by simple offers. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open MeasureTheory Filter Topology

variable {Ω Action : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace Action] [TopologicalSpace.SeparableSpace Action] [Nonempty Action]

public theorem select_payoffs (f : Ω → Action → ℝ) {g : Ω → ℝ}
    (c : ∀ z, Continuous (f z))
    (m : ∀ d : SimpleFunc Ω Action, AEMeasurable (fun z => f z (d z)) μ)
    (pt : ∀ᵐ z ∂μ, IsLUB (Set.range (f z)) (g z) ∧ ∀ a, 0 ≤ f z a)
    (int : Integrable g μ) :
    ∃ r : ℕ → SimpleFunc Ω Action,
      Tendsto (fun n => ∫ z, f z (r n z) ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) := by
  obtain ⟨u, du⟩ := TopologicalSpace.exists_dense_seq Action
  have best n : ∃ d : SimpleFunc Ω Action, ∀ᵐ z ∂μ, ∀ i < n, f z (u i) ≤ f z (d z) := by
    induction n with
    | zero => exact ⟨.const _ (u 0), Eventually.of_forall fun _ i h => False.elim (by omega)⟩
    | succ n ih =>
      obtain ⟨d,h⟩ := ih
      let t := SimpleFunc.const Ω (u n)
      have set := measurableSet_le (m d).measurable_mk (m t).measurable_mk
      refine ⟨.piecewise _ set t d, ?_⟩
      filter_upwards [h, (m d).ae_eq_mk, (m t).ae_eq_mk] with z hz hd ht i hi
      rw [SimpleFunc.piecewise_apply]
      split
      · rename_i hle
        have le : f z (d z) ≤ f z (t z) := hd.le.trans (le_trans hle ht.ge)
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hil
        · exact le_rfl
        · exact (hz i hil).trans le
      · rename_i hle
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hil
        · exact ht.le.trans ((le_of_not_ge hle).trans hd.ge)
        · exact hz i hil
  choose r best using best
  refine ⟨r, tendsto_integral_of_dominated_convergence g
    (fun n => (m (r n)).aestronglyMeasurable) int (fun n => ?_) ?_⟩
  · filter_upwards [pt] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hz.2 _)]
    exact hz.1.1 (Set.mem_range_self _)
  · filter_upwards [pt, ae_all_iff.mpr best] with z hz hz'
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha =>
      Eventually.of_forall fun n => (hz.1.1 (Set.mem_range_self _)).trans_lt ha⟩
    obtain ⟨_, ⟨x,rfl⟩, hx, -⟩ := hz.1.exists_between ha
    obtain ⟨i, hi⟩ := du.exists_mem_open (isOpen_lt continuous_const (c z)) ⟨x,hx⟩
    filter_upwards [eventually_gt_atTop i] with n hn
    exact lt_of_lt_of_le hi (hz' n i hn)

end OAI.NumberTheory.Langlands.BlochKato.Transverse
