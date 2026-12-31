module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Binary and fair coin measure

The law of `binary` on the unit interval agrees with fair coin measure on
prefix cylinders, hence on all Borel sets. `fraction` maps back and the two
are inverses almost everywhere.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Four
public noncomputable section

open Set MeasureTheory

/-- Independent fair bits. -/
@[expose] def fair : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ => (PMF.uniformOfFintype Bool).toMeasure)

instance : IsProbabilityMeasure fair := by
  unfold fair
  infer_instance

theorem fair_prefix (t : ℕ → Bool) (n : ℕ) :
    fair {u | ∀ k < n, u k = t k} = 2⁻¹ ^ n := by
  change fair (PiNat.cylinder t n) = _
  have h (i) : (PMF.uniformOfFintype Bool).toMeasure {t i} = 2⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  rw [PiNat.cylinder_eq_pi, fair, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [h, Finset.prod_const, Finset.card_range]

theorem ae_not_dyadic : ∀ᵐ x : ℝ, ¬Dyadic x := by
  simp only [ae_iff, not_not]
  exact countable_dyadic.measure_zero _

theorem measurable_binary : Measurable binary :=
  Measurable.of_eval fun k =>
    (measurable_of_countable (fun z : ℤ => decide (z % 2 = 1))).comp
      (Int.floor_mono.measurable.comp (measurable_id.mul_const (2 ^ (k + 1))))

theorem tape_measure_ext {μ ν : Measure (ℕ → Bool)} [IsFiniteMeasure μ]
    (h : ∀ t n, μ (PiNat.cylinder t n) = ν (PiNat.cylinder t n)) : μ = ν := by
  have hb := (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).borel_eq_generateFrom
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans hb) ?_ ?_ ?_
  · rintro _ ⟨_, n, rfl⟩ _ ⟨_, m, rfl⟩ ⟨t, ht, ht'⟩
    rw [← PiNat.mem_cylinder_iff_eq.mp ht, ← PiNat.mem_cylinder_iff_eq.mp ht']
    rcases le_total n m with hnm | hmn
    · exact ⟨_, _, inter_eq_self_of_subset_right (PiNat.cylinder_anti t hnm)⟩
    · exact ⟨_, _, inter_eq_self_of_subset_left (PiNat.cylinder_anti t hmn)⟩
  · rintro _ ⟨t, n, rfl⟩
    exact h t n
  · rw [← PiNat.cylinder_zero (fun _ => false)]
    exact h _ _

theorem binary_preserving : MeasurePreserving binary (volume.restrict (Ico 0 1)) fair := by
  refine ⟨measurable_binary, Eq.symm (tape_measure_ext fun t n => ?_)⟩
  have h : binary ⁻¹' PiNat.cylinder t n ∩ Ico 0 1 =
      Ico (truncation t n : ℝ) (truncation t n + 2⁻¹ ^ n) := by
    refine Set.ext fun x => ⟨fun ⟨hx, h0⟩ => (binary_prefix h0 t n).mp hx, fun hx => ?_⟩
    have h0 : x ∈ Ico (0 : ℝ) 1 :=
      Ico_subset_Ico (Rat.cast_nonneg.mpr (truncation_nonneg t n)) (truncation_bound t n) hx
    exact ⟨(binary_prefix h0 t n).mpr hx, h0⟩
  rw [Measure.map_apply measurable_binary (PiNat.isOpen_cylinder _ _ _).measurableSet,
    Measure.restrict_apply' measurableSet_Ico, h, Real.volume_Ico, add_sub_cancel_left,
    ENNReal.ofReal_pow (inv_pos_of_pos zero_lt_two).le, ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]
  exact fair_prefix _ _

theorem fraction_preserving :
    MeasurePreserving fraction fair (volume.restrict (Ico 0 1)) := by
  have hm := (Comp.comp_fraction (o := 0)).continuous.measurable
  refine ⟨hm, ?_⟩
  rw [← binary_preserving.map_eq, Measure.map_map hm measurable_binary]
  exact (Measure.map_congr ((ae_restrict_mem measurableSet_Ico).mono fun x hx =>
    (fraction_binary x).trans (Int.fract_eq_self.mpr hx))).trans Measure.map_id

theorem ae_binary_fraction : ∀ᵐ t ∂fair, binary (fraction t) = t :=
  (fraction_preserving.quasiMeasurePreserving.ae (ae_restrict_of_ae ae_not_dyadic)).mono
    fun _ => binary_fraction

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
