module

public import OAI.NumberTheory.Langlands.FuelAlgebra

/-!
Lower semicontinuity; finite fuel is stable under Lipschitz perturbation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p : L → Prop} {d e : L → ℝ}

private theorem fuel_twice (h : IsRaw p d) :
    fuel p d = ∫⁻ t, ENNReal.ofReal (2 * fuelKernel p d t) := by
  simp_rw [fuel, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [lintegral_const_mul _ h.measurable_kernel.ennreal_ofReal, ENNReal.ofReal_ofNat]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

theorem fuel_le_liminf (h : IsRaw p d) {q : ι → L → Prop} {f : ι → L → ℝ}
    (hf : ∀ i, IsRaw (q i) (f i))
    (hp : ∀ t b, b < rawProfit p d t → ∀ᶠ i in l, b < rawProfit (q i) (f i) t)
    (ht : ∀ b, d ⊤ < b → ∀ᶠ i in l, f i ⊤ < b) :
    fuel p d ≤ liminf (fun i => fuel (q i) (f i)) l := by
  simp_rw [fuel_twice h, fun i => fuel_twice (hf i)]
  refine le_trans ?_ (lintegral_liminf_le
    (fun i => ((hf i).measurable_kernel.const_mul 2).ennreal_ofReal))
  refine lintegral_mono fun t => le_of_forall_lt_imp_le_of_dense (fun b hb => ?_)
  have hb' : b ≠ ⊤ := (hb.trans_le le_top).ne
  rw [ENNReal.lt_ofReal_iff_toReal_lt hb'] at hb
  let ε := (2 * fuelKernel p d t - b.toReal) / 5
  have hε : 0 < ε := by unfold ε; linarith
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hp t _ (sub_lt_self _ hε), ht _ (lt_add_of_pos_right _ hε)] with i hi hi'
  refine le_of_lt ((ENNReal.lt_ofReal_iff_toReal_lt hb').mpr ?_)
  unfold ε at *
  unfold fuelKernel at *
  split_ifs at * <;> linarith

theorem fuel_le_liminf_pointwise (h : IsRaw p d) {f : ι → L → ℝ}
    (hf : ∀ i, IsRaw p (f i))
    (ht : ∀ x, p x → Tendsto (fun i => f i x) l (𝓝 (d x))) :
    fuel p d ≤ liminf (fun i => fuel p (f i)) l := by
  refine fuel_le_liminf h hf ?_ (fun _ hb => (ht _ h.top).eventually (gt_mem_nhds hb))
  intro t b hb
  have ex : ∃ x, p x ∧ b < d x - t * rk x := by
    by_contra! he
    exact hb.not_ge (h.profit_le he)
  obtain ⟨x, hx, hx'⟩ := ex
  exact (((ht _ hx).sub_const _).eventually (lt_mem_nhds hx')).mono
    (fun i hi => lt_of_lt_of_le hi ((hf i).net_le hx _))

theorem fuel_le_liminf_pointwise_eventually (h : IsRaw p d) {f : ι → L → ℝ}
    (hf : ∀ᶠ i in l, IsRaw p (f i))
    (ht : ∀ x, p x → Tendsto (fun i => f i x) l (𝓝 (d x))) :
    fuel p d ≤ liminf (fun i => fuel p (f i)) l := by
  classical
  let g i := if IsRaw p (f i) then f i else d
  have he : f =ᶠ[l] g := hf.mono (fun i hi => (ite_eq_left hi).symm)
  rw [liminf_congr (show (fun i => fuel p (f i)) =ᶠ[l] fun i => fuel p (g i)
    from he.mono fun i hi => congrArg (fun d => fuel p d) hi)]
  exact fuel_le_liminf_pointwise h (fun i => by unfold g; split <;> assumption)
    (fun x hx => (ht x hx).congr' (he.mono fun i hi => congrFun hi x))

namespace IsRaw

theorem of_slope_bound (hb : p ⊥) (ht : p ⊤) (h0 : d ⊥ = 0)
    {C} (hC : ∀ x, p x → d x ≤ C * rk x) :
    IsRaw p d where
  bot := hb
  top := ht
  zero := h0
  bounded := ⟨|C| * rk (⊤ : L), fun x hx => (hC x hx).trans (mul_le_mul (le_abs_self _)
    (rk_mono le_top) (rk_nonneg x) (abs_nonneg C))⟩

theorem fuel_lt_top_of_bounds (h : IsRaw p d) {C}
    (hC : ∀ x, p x → d x ≤ C * rk x)
    (hC' : ∀ x, p x → d x - d ⊤ ≤ C * (rk (⊤ : L) - rk x)) :
    fuel p d < ⊤ := by
  have hz (t) (ht : t ∉ Icc (-C) C) : fuelKernel p d t = 0 := by
    apply le_antisymm _ (h.kernel_nonneg _)
    apply sub_nonpos.mpr
    refine h.profit_le fun x hx => ?_
    split
    · next e =>
      have : C ≤ -t := by
        by_contra! e'
        exact ht ⟨by linarith, by linarith⟩
      have := (hC' _ hx).trans (mul_le_mul_of_nonneg_right this
        (sub_nonneg.mpr (rk_mono le_top)))
      linarith
    · next e =>
      have : C ≤ t := by
        by_contra! e'
        exact ht ⟨by linarith, e'.le⟩
      exact sub_nonpos.mpr ((hC _ hx).trans (mul_le_mul_of_nonneg_right this (rk_nonneg x)))
  have he : (Icc (-C) C).indicator (fuelKernel p d) = fuelKernel p d := by
    ext t
    by_cases ht : t ∈ Icc (-C) C
    · rw [indicator_of_mem ht]
    rw [indicator_of_notMem ht, hz t ht]
  have hint : Integrable (fuelKernel p d) := by
    rw [← he, integrable_indicator_iff measurableSet_Icc]
    exact h.locallyIntegrable_kernel.integrableOn_isCompact isCompact_Icc
  refine ENNReal.mul_lt_top (by norm_num) ?_
  exact lt_of_le_of_lt (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (le_abs_self _)))
    (by simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hint.2)

theorem fuel_add_lt_top_iff (h : IsRaw p d) {e : L → ℝ} (h0 : e ⊥ = 0) {C}
    (hC : ∀ x, p x → |e x| ≤ C * rk x)
    (hC' : ∀ x, p x → |e x - e ⊤| ≤ C * (rk (⊤ : L) - rk x)) :
    fuel p (fun x => d x + e x) < ⊤ ↔ fuel p d < ⊤ := by
  have hp x hx := (le_abs_self _).trans (hC x hx)
  have hn x hx := (neg_le_abs _).trans (hC x hx)
  have he := of_slope_bound h.bot h.top h0 hp
  constructor
  · intro hf
    have hen := of_slope_bound h.bot h.top (d := fun x => -e x) (by rw [h0, neg_zero]) hn
    have hfen := hen.fuel_lt_top_of_bounds hn (fun x hx => by
      linarith [(neg_le_abs _).trans (hC' x hx)])
    simpa using (h.add he).fuel_add_lt_top hen hf hfen
  · intro hf
    exact h.fuel_add_lt_top he hf (he.fuel_lt_top_of_bounds hp
      (fun x hx => (le_abs_self _).trans (hC' x hx)))

end OAI.NumberTheory.Langlands.IsRaw
