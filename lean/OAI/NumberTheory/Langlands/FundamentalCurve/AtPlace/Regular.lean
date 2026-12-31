module

public import OAI.NumberTheory.Langlands.Prolong.Fiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Presentation
public import OAI.NumberTheory.Langlands.WeilDegree.RegProbability
import OAI.NumberTheory.Langlands.SU2.PoissonTransform

/-!
# Regular part on each slice
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v} (S : Presentation P)

abbrev periodMass (v : FinPlace F) := ENNReal.ofReal (step v)
lemma periodMass_ne_zero (v : FinPlace F) : periodMass v ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (step_pos v)).ne'

def stepSlice (P : Prolong K ι v) (m : ℕ) : Set P.D :=
  {d | (P.time d).toAdd = m * step v}

omit [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
lemma compact_stepSlice (P : Prolong K ι v) (m : ℕ) : IsCompact (stepSlice P m) :=
  (TimeGroup.proper_tau P.D).isCompact_preimage isCompact_singleton

namespace Presentation

open MeasureTheory.Langlands

def regular (m : ℕ) : Measure P.D :=
  (regSlice S.W m).map S.joint

instance (m) : IsProbabilityMeasure (S.regular m) :=
  (Measure.isProbabilityMeasure_map_iff
      (map_continuous S.joint).measurable.aemeasurable).mpr inferInstance

/-- Comparison enabling extraction of a remainder. -/
structure Estimates [HasContact K] : Prop where
  lower (m) (s) (hs : MeasurableSet s) (off : 1 ∉ s) :
    periodMass v * S.regular m s ≤ (P.massD.restrict (stepSlice P m)) s
  upper (m) (s) (hs : MeasurableSet s) (off : m = 0 → s ⊆ (S.W : Set P.D)ᶜ) :
    (P.massD.restrict (stepSlice P m)) s ≤ periodMass v * S.regular m s

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
lemma joint_slice (z) (m : ℕ) : S.joint z ∈ stepSlice P m ↔ deg z.1 = m := by
  simpa [stepSlice] using S.time_joint_iff z m

lemma ae_uniform_slice {ν : Measure SU2} [IsProbabilityMeasure ν] (m : ℕ) :
    ∀ᵐ d ∂((degHaar S.W m).prod ν).map S.joint, d ∈ stepSlice P m := by
  have h : ∀ᵐ w ∂degHaar S.W m, deg w = m := by
    rw [degHaar, ae_map_iff (measurable_const_mul _).aemeasurable
      (measurableSet_eq_fun continuous_deg.measurable measurable_const)]
    filter_upwards [ae_subHaar (inertia S.W)] with w hw
    simp [(mem_inertia _).mp hw]
  rw [ae_map_iff (map_continuous S.joint).measurable.aemeasurable (by exact (compact_stepSlice P m).measurableSet)]
  simp_rw [joint_slice]
  exact Measure.quasiMeasurePreserving_fst.ae h

lemma param_mem (v : FinPlace F) (m : ℕ) :
    Real.exp (-(m * step v) / 2) ∈ Icc 0 1 := by
  have := step_pos v
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (by rw [neg_div,neg_nonpos]; positivity)⟩

lemma regular_ae (m) : ∀ᵐ d ∂S.regular m, d ∈ stepSlice P m := by
  rw [regular,regSlice,S.q_eq]
  have := SU2.probability_poissonMeasure (param_mem v m)
  exact S.ae_uniform_slice m

lemma haar_right {w : S.W} (hw : deg w = 0) (m : ℕ) :
    (degHaar S.W m).map (· * w) = degHaar S.W m := by
  rw [degHaar,Measure.map_map (measurable_mul_const _) (measurable_const_mul _)]
  simp only [Function.comp_def,mul_assoc]
  rw [← Function.comp_def (f := (_ * ·)), ← Measure.map_map
    (measurable_const_mul _) (measurable_mul_const _), map_mul_right_subHaar hw]

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Presentation
