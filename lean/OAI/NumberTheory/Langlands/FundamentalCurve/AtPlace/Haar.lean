module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Regular

/-!
# Uniform sliced Haar
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open MeasureTheory.Langlands

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

private theorem uniqueness {D : Type} [Group D] [MeasurableSpace D] [MeasurableMul₂ D]
    (μ ν : Measure D) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (s : Set D) (hs : ∀ᵐ x ∂μ, x ∈ s) (ht : ∀ᵐ x ∂ν, x ∈ s)
    (hμ : ∀ x ∈ s, ∀ y ∈ s, μ.map (x * y⁻¹ * ·) = μ)
    (hν : ∀ x ∈ s, ∀ y ∈ s, ν.map (· * (x⁻¹ * y)) = ν) :
    μ = μ univ • ν := by
  obtain ⟨y,hy⟩ := ht.exists
  ext t h
  calc
    μ t = (ν.prod μ) ((fun z => z.1 * y⁻¹ * z.2) ⁻¹' t) := by
      rw [Measure.prod_apply (h.preimage (by fun_prop))]
      refine (show μ t = ∫⁻ _ : D, μ t ∂ν by simp).trans (lintegral_congr_ae ?_)
      filter_upwards [ht] with x hx
      exact (congrArg (fun p : Measure D => p t) (hμ x hx y hy).symm).trans
        (Measure.map_apply (measurable_const_mul _) h)
    _ = _ := by
      simp only [mul_assoc, Measure.smul_apply, smul_eq_mul]
      rw [Measure.prod_apply_symm (h.preimage (by fun_prop)),
        show μ univ * ν t = ∫⁻ _ : D, ν t ∂μ by rw [lintegral_const,mul_comm]]
      refine lintegral_congr_ae ?_
      filter_upwards [hs] with x hx
      exact (Measure.map_apply (measurable_mul_const _) h).symm.trans
        (congrArg (fun p : Measure D => p t) (hν y hy x hx))

variable [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v} (S : Presentation P)
open TimeGroup

lemma uniform (m : ℕ) :
    (beta P.D).restrict (stepSlice P m) =
      periodMass v • ((degHaar S.W m).prod (haarProb SU2)).map S.joint := by
  have c := compact_stepSlice P m
  have j := (map_continuous S.joint).measurable
  have : IsProbabilityMeasure (((degHaar S.W m).prod (haarProb SU2)).map S.joint) :=
    (Measure.isProbabilityMeasure_map_iff j.aemeasurable).mpr inferInstance
  have : IsFiniteMeasure ((beta P.D).restrict (stepSlice P m)) :=
    isFiniteMeasure_restrict.mpr c.measure_lt_top.ne
  have ht : (m * step v : ℝ) ∈ grid (step v) := by
    rw [grid_pos (step_pos v)]
    exact ⟨m,by simp⟩
  have hm : (beta P.D).restrict (stepSlice P m) univ = periodMass v := by
    rw [Measure.restrict_apply_univ]
    exact P.stabilizer_period.beta_time_singleton (step_pos v) ht
  rw [← hm]
  refine uniqueness _ _ _ (ae_restrict_mem c.measurableSet) (S.ae_uniform_slice _) ?_ ?_
  · intro x hx y hy
    have pre : (x*y⁻¹ * ·) ⁻¹' stepSlice P m = stepSlice P m := by
      change (P.time x).toAdd = _ at hx
      change (P.time y).toAdd = _ at hy
      ext
      simp [stepSlice,hx,hy]
    have h := Measure.restrict_map (μ := beta P.D)
      (measurable_const_mul (x*y⁻¹)) c.measurableSet
    rw [pre,map_mul_left_eq_self] at h
    exact h.symm
  · intro x hx y hy
    obtain ⟨a,rfl⟩ := S.joint_surjective x
    obtain ⟨b,rfl⟩ := S.joint_surjective y
    let e := a⁻¹*b
    have he : deg e.1 = 0 := by
      simp [e,(S.joint_slice _ _).mp hx,(S.joint_slice _ _).mp hy]
    rw [Measure.map_map (measurable_mul_const _) j,← map_inv,← map_mul]
    simp only [Function.comp_def,← map_mul]
    change Measure.map (S.joint ∘ Prod.map (· * e.1) (· * e.2)) _ = _
    rw [← Measure.map_map j (by fun_prop),
      ← Measure.map_prod_map _ _ (measurable_mul_const _) (measurable_mul_const _),
      S.haar_right he,map_mul_right_eq_self]

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
