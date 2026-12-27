module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Spot

/-!
# Exhausting a mean with a lower density bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal

/-- The absolutely continuous part (for our sigma finite measures). -/
def smooth (μ : Measure ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (g μ x)

lemma smooth_le (μ : Measure ℝ) : smooth μ ≤ μ :=
  (withDensity_mono (Eventually.of_forall fun _ => ENNReal.ofReal_toReal_le)).trans
    (μ.withDensity_rnDeriv_le volume)

variable {μ : Measure ℝ} {i : Bool} {c : ℝ} {s : Set ℝ}

lemma Local.smooth_restrict (h : Local μ) (hs : MeasurableSet s)
    (ac : μ.restrict s ≪ volume) :
    (smooth μ).restrict s = μ.restrict s := by
  have := h.sf
  calc
    _ = volume.withDensity ((μ.restrict s).rnDeriv volume) := by
      rw [smooth, restrict_withDensity hs, ← withDensity_indicator hs]
      apply withDensity_congr_ae
      filter_upwards [μ.rnDeriv_restrict volume hs, μ.rnDeriv_lt_top volume] with x hx fin
      rw [hx]
      by_cases hx : x ∈ s <;> simp [hx, g, ENNReal.ofReal_toReal fin.ne]
    _ = _ := Measure.withDensity_rnDeriv_eq _ _ ac

lemma Scaled.ac (e : Scaled s i μ c) : μ.restrict s ≪ volume := by
  rw [e]
  apply Measure.AbsolutelyContinuous.smul_left
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (withDensity_absolutelyContinuous _ _)

lemma smul_ideal (hc : 0 ≤ c) :
    ENNReal.ofReal c • ideal i = volume.withDensity (fun x => ENNReal.ofReal (c * rate i x)) := by
  simp_rw [ENNReal.ofReal_mul hc]
  exact (withDensity_smul _ (measurable_rate i).ennreal_ofReal).symm

lemma Scaled.density (e : Scaled s i μ c) (hc : 0 ≤ c) (h : Local μ) (hs : MeasurableSet s) :
    ∀ᵐ x ∂volume, x ∈ s → g μ x = c * rate i x := by
  have eq := (h.smooth_restrict hs e.ac).trans e
  rw [← Measure.restrict_smul, smul_ideal hc, smooth, restrict_withDensity hs, restrict_withDensity hs,
    withDensity_eq_iff_of_sigmaFinite (measurable_g μ).ennreal_ofReal.aemeasurable
      ((measurable_rate i).const_mul c).ennreal_ofReal.aemeasurable] at eq
  rw [← ae_restrict_iff' hs]
  filter_upwards [eq] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (g_nonneg μ x) (mul_nonneg hc (rate_nonneg _ _))).mp hx

namespace Tint
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T : Tint P)

lemma fill {c} (hc : UnitPaid P c)
    (lo : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 0 < x → c ω * rate i x ≤ g (T.μ ω i) x) :
    ∀ᵐ ω ∂P, Scaled T.clean i (T.μ ω i) (c ω) := by
  change (fun ω => (T.μ ω i).restrict T.clean) =ᵐ[P] _
  have p₀ : Nonempty Patches := (patch_nhds one_ne_zero).nonempty
  refine (Paid.saturate_measure (fun p => patch p ∪ T.cleanᶜ) ?_ ?_ ?_).symm
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ T.clean
    · obtain ⟨p,h⟩ := patch_nhds (show 0 < x from T.clean_pos hx).ne'
      exact mem_iUnion.mpr ⟨p, Or.inl (mem_of_mem_nhds h)⟩
    · exact mem_iUnion.mpr ⟨p₀.some, Or.inr hx⟩
  · intro p
    have hm := (show MeasurableSet (patch p) from measurableSet_Icc).inter T.clean_meas
    have e := T.mean i hm inter_subset_right
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' T.clean_meas,
      union_inter_distrib_right, compl_inter_self, union_empty]
    refine ⟨_, ?_, hc.mul _, (T.meas i hm).aemeasurable, e⟩
    rw [← e]
    exact ne_top_of_le_ne_top (T.finite i isCompact_Icc p.prop)
      (lintegral_mono fun _ => measure_mono inter_subset_left)
  · filter_upwards [lo] with ω h
    refine le_trans ?_ (Measure.restrict_mono Subset.rfl (smooth_le _))
    rw [← Measure.restrict_smul, smul_ideal (hc.nonneg ω), smooth,
      restrict_withDensity T.clean_meas, restrict_withDensity T.clean_meas]
    exact withDensity_mono ((ae_restrict_iff' T.clean_meas).mpr (h.mono fun x hx hx' =>
      ENNReal.ofReal_le_ofReal (hx (T.clean_pos hx'))))

end Tint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
