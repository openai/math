module

public import OAI.NumberTheory.Langlands.FromWave
import OAI.NumberTheory.Langlands.EulerData.Z
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.NumberTheory.Langlands.EulerData.CountBounds
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# The uniform conductor bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Set _root_.MeasureTheory

namespace EulerData

/-- Absolute constant for Corollary fc:flow:uniformconductor. -/
@[no_expose] def conductorConstant : ℝ := uniformZ.choose

theorem conductorConstant_pos : 0 < conductorConstant :=
  uniformZ.choose_spec.1

variable {F : Type} [Field F] [NumberField F]
    {D : EulerData F} {Z : Measure ℝ} {b : ℝ → ℕ}

theorem HasFreq.conductor_bound (h : D.HasFreq Z b) (hp : D.CountParams b) (T : ℝ) :
    Z.real (Icc (T-1) (T+1)) ≤ conductorConstant * D.countWeight T := by
  have := h.bound.growth.isLocallyFiniteMeasure
  have hf := h.bound.finite_inter_support (show IsCompact (Icc (T-1) (T+1)) from isCompact_Icc)
  have he : Z.real (Icc (T-1) (T+1)) = Z.real ↑hf.toFinset := by
    rw [hf.coe_toFinset]
    apply measureReal_congr
    filter_upwards [Measure.support_mem_ae (μ := Z)] with x hx
    exact propext ⟨fun h ↦ ⟨h,hx⟩, fun h ↦ h.1⟩
  rw [he, ← sum_measureReal_singleton]
  have hz : D.HasZ (fun t ↦ Z.real {t}) b := ⟨fun _ ↦ measureReal_nonneg, h.trace_atoms⟩
  refine uniformZ.choose_spec.2 hp hz T hf.toFinset (fun x hx ↦ ?_)
  obtain ⟨⟨lo,hi⟩,_⟩ := hf.mem_toFinset.mp hx
  rw [abs_le]; constructor <;> linarith

end EulerData

namespace HeckeLFunctions

open EulerData FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [FullLocal K] [MeasurableSpace K] [Wave K]
    [CharacterLaw K] [Wave.FieldLaws K] [EulerBounds K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

/-- P2 fc:flow:uniformconductor on the *measure*, even before
constructing a harmonic realization. -/
theorem conductor_bound (E : URep.Class (ZF K ι)) {M : ℝ}
    (hM : ∀ μ ∈ E.euler.shifts, ‖μ‖ ≤ M) (T : ℝ) :
    (Wave.freqSub (KF K ι) E.dual).real (Icc (T-1) (T+1)) ≤ conductorConstant *
      (Real.log E.euler.conductor +
        Module.finrank ℚ F * E.dim * Real.log (2 + M + |T|)) := by
  apply ((hasFreq E).conductor_bound (EulerBounds.countParams E) T).trans
  have h := countWeight_le hM T
  rw [EulerBounds.shifts_card E, Nat.cast_mul] at h
  exact mul_le_mul_of_nonneg_left h conductorConstant_pos.le

variable [UniformLaw K] {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    (π : ZF K ι →ₜ* G)

section
omit [MeasurableSpace K] [Wave K] [CharacterLaw K] [Wave.FieldLaws K]

theorem weight_level (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (T : ℝ),
      A * (ρ.val.comp π).euler.countWeight T ≤
        C * ρ.dim * Real.log (2 + ρ.casimir + |T|) := by
  obtain ⟨B,hB,h⟩ := UniformLaw.bound π
  obtain ⟨C,hC,h'⟩ := countWeight_le_level (F := F) B B (Module.finrank ℚ F)
    hB.le hB.le (by positivity)
  refine ⟨A*C, mul_nonneg hA hC, fun ρ T ↦ ?_⟩
  rw [mul_assoc A, mul_assoc A]
  refine mul_le_mul_of_nonneg_left
    (h' _ _ _ T (by positivity) ρ.casimir_nonneg ?_ (h ρ).1 (h ρ).2) hA
  rw [EulerBounds.shifts_card, Nat.cast_mul, URep.Class.dim_comp]

theorem spectrum_level :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (m : ℝ → ℕ),
      (ρ.val.comp π).euler.HasSpectrum m (ρ.val.comp π).timeMult →
      ∀ (T : ℝ) (s : Finset ℝ), (∀ t ∈ s, |t - T| ≤ 1) →
        (∑ t ∈ s, (m t : ℝ)) ≤ C * ρ.dim * Real.log (2 + ρ.casimir + |T|) := by
  obtain ⟨A,hA,h⟩ := uniformCount
  obtain ⟨C,hC,h'⟩ := weight_level π A hA.le
  exact ⟨C,hC, fun ρ m hm T s hs ↦
    (h (EulerBounds.countParams _) hm T s hs).trans (h' ρ T)⟩

end

theorem freq_level :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (T : ℝ),
      (Wave.freqSub (KF K ι) (ρ.val.comp π).dual).real (Icc (T-1) (T+1)) ≤
        C * ρ.dim * Real.log (2 + ρ.casimir + |T|) := by
  obtain ⟨C,hC,h⟩ := weight_level π conductorConstant conductorConstant_pos.le
  exact ⟨C,hC, fun ρ T ↦
    ((hasFreq _).conductor_bound (EulerBounds.countParams _) T).trans (h ρ T)⟩

end HeckeLFunctions

end OAI.NumberTheory.Langlands
