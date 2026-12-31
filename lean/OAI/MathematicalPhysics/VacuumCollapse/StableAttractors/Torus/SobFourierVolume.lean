module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The volume measure on the torus

`μ d` is a probability measure; integrability and a.e. statements
are equivalent to those on the half-open cube with Lebesgue measure.
`hasSum_unfold`: unfold Euclidean integration into a sum over translates.

This is the first layer, used for periodization in `Periodize`.
For periodic-function theory (e.g. invariance under translation) see
`Haar`, which builds on both.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real

variable {d : ℕ}

theorem volume_cube (d : ℕ) : volume (cube d) = ENNReal.ofReal ((2 * π)^d) := by
  rw [cube_pi, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioc, show π + π = 2 * π by ring, ENNReal.ofReal_pow Real.two_pi_pos.le]

instance probabilityμ (d : ℕ) : IsProbabilityMeasure (μ d) := by
  constructor
  rw [μ, Measure.smul_apply, Measure.restrict_apply_univ, volume_cube, smul_eq_mul,
    ← ENNReal.ofReal_mul (cvol_nonneg _), cvol, inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

theorem μ_le_restrict (d : ℕ) : μ d ≤ volume.restrict (cube d) := by
  intro s
  rw [μ, Measure.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal (cvol_le_one d))

theorem restrict_eq_smul_μ (d : ℕ) :
    volume.restrict (cube d) = ENNReal.ofReal ((2*π)^d) • μ d := by
  rw [μ, smul_smul, ← ENNReal.ofReal_mul (by positivity), cvol,
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]

theorem restrict_absolutelyContinuous_μ (d : ℕ) : volume.restrict (cube d) ≪ μ d :=
  Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr (cvol_pos d)).ne'

theorem ae_cube (d : ℕ) : ∀ᵐ x ∂μ d, x ∈ cube d :=
  (Measure.absolutelyContinuous_of_le (μ_le_restrict d)).ae_le
    (ae_restrict_mem (measurableSet_cube d))

theorem ae_μ_iff {P : X d → Prop} :
    (∀ᵐ x ∂μ d, P x) ↔ (∀ᵐ x ∂volume, x ∈ cube d → P x) := by
  rw [← ae_restrict_iff' (measurableSet_cube d)]
  exact ⟨fun h => (restrict_absolutelyContinuous_μ d).ae_le h,
    fun h => (Measure.absolutelyContinuous_of_le (μ_le_restrict d)).ae_le h⟩

theorem absolutelyContinuous_μ (d : ℕ) : μ d ≪ volume :=
  Measure.absolutelyContinuous_of_le ((μ_le_restrict d).trans Measure.restrict_le_self)

theorem Per.ae_iff {P : X d → Prop} (h : Per P) :
    (∀ᵐ x ∂μ d, P x) ↔ (∀ᵐ x ∂volume, P x) := by
  refine ⟨fun hp => ?_, fun hp => (absolutelyContinuous_μ d).ae_le hp⟩
  have he (k : Z d) : ∀ᵐ x ∂volume, x + step k ∈ cube d → P (x + step k) :=
    (measurePreserving_add_right volume (step k)).quasiMeasurePreserving.ae
      (ae_μ_iff.mp hp)
  filter_upwards [ae_all_iff.mpr he] with x hx
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  exact (h x k).mp (hx k hk)

variable {E : Type*} [NormedAddCommGroup E] {f : X d → E} {p : ENNReal}

theorem memLp_μ_iff : MemLp f p (μ d) ↔ MemLp f p (volume.restrict (cube d)) := by
  refine ⟨fun h => ?_, fun h => h.mono_measure (μ_le_restrict d)⟩
  rw [restrict_eq_smul_μ]
  exact h.smul_measure ENNReal.ofReal_ne_top

theorem integrable_μ_iff : Integrable f (μ d) ↔ IntegrableOn f (cube d) := by
  rw [IntegrableOn, ← memLp_one_iff_integrable, ← memLp_one_iff_integrable, memLp_μ_iff]

theorem memLp_μ (hc : Continuous f) (p : ENNReal) : MemLp f p (μ d) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall 0 π).exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C
    ((ae_cube d).mono fun _ hx => hC _ (cube_subset_ball d hx))

theorem integrable_μ (hc : Continuous f) : Integrable f (μ d) :=
  memLp_one_iff_integrable.mp (memLp_μ hc 1)

theorem mass_μ {r : ℝ} (hm : AEStronglyMeasurable f (μ d)) (hb : ∀ x ∈ cube d, ‖f x‖ ≤ r) :
    Mass (μ d) f r := by
  have h := (ae_cube d).mono hb
  have hi := (integrable_const r).mono' hm h
  exact ⟨hi, by simpa using integral_mono_ae hi.norm (integrable_const r) h⟩

theorem integral_μ [NormedSpace ℝ E] (f : X d → E) :
    ∫ x, f x ∂μ d = cvol d • ∫ x in cube d, f x := by
  rw [μ, integral_smul_measure, ENNReal.toReal_ofReal (cvol_nonneg _)]

/-- Unfold the integral into normalized integrals over translates. -/
theorem hasSum_unfold [NormedSpace ℝ E] (hf : Integrable f) :
    HasSum (fun k => ∫ x, f (x + step k) ∂μ d) (cvol d • ∫ x, f x) := by
  let s (k) := (· + step k) ⁻¹' cube d
  have hs : (⋃ k, s k) = Set.univ := (orbit_eq_iUnion _).symm.trans (orbit_cube d)
  have hd : Pairwise (Function.onFun Disjoint s) := fun _ _ h =>
    Set.disjoint_left.mpr fun {x} hx hx' => h ((existsUnique_cube x).unique hx hx')
  have h := hasSum_integral_iUnion
    (fun k => (measurableSet_cube d).preimage (by fun_prop)) hd hf.integrableOn
  rw [hs, setIntegral_univ] at h
  apply (Equiv.neg (Z d)).hasSum_iff.mp
  refine (h.const_smul (cvol d)).congr_fun fun k => ?_
  rw [Function.comp_apply, Equiv.neg_apply, integral_μ]
  have e := (measurePreserving_add_right volume (step k)).setIntegral_preimage_emb
    (Homeomorph.addRight _).measurableEmbedding (fun x => f (x + step (-k))) (cube d)
  rw [← e]
  simp [step_neg]

theorem Per.aestronglyMeasurable (hf : Per f) (hm : AEStronglyMeasurable f (μ d)) :
    AEStronglyMeasurable f volume := by
  have h := hm.mono_ac (restrict_absolutelyContinuous_μ d)
  rw [← Measure.restrict_univ (μ := volume), ← orbit_cube d, orbit_eq_iUnion]
  refine aestronglyMeasurable_iUnion_iff.mpr fun k => ?_
  rw [← show f ∘ (· + step k) = f from funext fun x => hf x k]
  exact h.comp_measurePreserving ((measurePreserving_add_right _ _).restrict_preimage
    (measurableSet_cube d))

theorem continuous_integral_μ [NormedSpace ℝ E] {P : Type*} [TopologicalSpace P]
    {f : P → X d → E} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p => ∫ x, f p x ∂μ d) := by
  have hi p : Integrable (f p) (μ d) :=
    integrable_μ (hf.comp (continuous_const.prodMk continuous_id))
  refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr fun ε he => ?_
  have hw : ∀ᶠ q in nhds p, ∀ x ∈ Metric.closedBall 0 π, ‖f q x - f p x‖ < ε/2 :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun x _ =>
      (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm.continuousAt.eventually
        (gt_mem_nhds (by simpa using half_pos he))
  filter_upwards [hw] with q hq
  rw [dist_eq_norm_sub, ← integral_sub (hi q) (hi p)]
  refine (norm_integral_le_of_norm_le_const (C := ε/2)
    ((ae_cube d).mono fun x hx => (hq x (cube_subset_ball d hx)).le)).trans_lt ?_
  simpa using half_lt_self he

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
