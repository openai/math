module

public import OAI.NumberTheory.Langlands.FourierDefs
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.UDual.Schur
public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fejér kernels on compact groups

Finite central expansions with nonnegative coefficients, which are also pointwise
nonnegative probability densities. Existence of an approximate identity in
`FejerExist`.
-/

@[expose] public section
noncomputable section

namespace OAI.GroupTheory.Langlands

open MeasureTheory.Langlands NumberTheory.Langlands
open _root_.MeasureTheory Filter Set
open scoped Topology ComplexConjugate

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Finite nonnegative central Fourier expansion, giving a probability density. -/
structure FejerKernel where
  density : G → ℝ
  continuous : Continuous density
  nonneg (g) : 0 ≤ density g
  prob : ∫ g, density g ∂haarProb G = 1
  indices : Finset (UDual G)
  weight : UDual G → ℝ
  weight_nonneg (ρ) : 0 ≤ weight ρ
  weight_off {ρ} : ρ ∉ indices → weight ρ = 0
  expansion (g : G) : (density g : ℂ) =
    ∑ ρ ∈ indices, weight ρ * ρ.dim * ρ.char g

variable {G}

/-- Uniformly small outside neighborhoods. -/
def IsFejerApprox (k : ℕ → FejerKernel G) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ g ∉ U, (k n).density g ≤ ε

namespace FejerKernel
variable (k : FejerKernel G)

/-- The corresponding complex function. -/
def poly : C(G, ℂ) :=
  ⟨fun g => k.density g, Complex.continuous_ofReal.comp k.continuous⟩

@[simp] lemma poly_apply (g : G) : k.poly g = (k.density g : ℂ) := rfl

lemma central (x g : G) : k.density (x*g*x⁻¹) = k.density g := by
  rw [← Complex.ofReal_inj, k.expansion, k.expansion]
  simp only [UDual.char, URep.char_conj]

@[simp] lemma density_inv (g : G) : k.density g⁻¹ = k.density g := by
  rw [← Complex.ofReal_inj, ← Complex.conj_ofReal (k.density g), k.expansion, k.expansion]
  simp [UDual.char, URep.char_inv]

lemma integrable : Integrable k.density (haarProb G) :=
  k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The corresponding probability. -/
def measure : Measure G :=
  (haarProb G).withDensity fun g => ENNReal.ofReal (k.density g)

instance : IsProbabilityMeasure k.measure where
  measure_univ := by
    rw [measure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal k.integrable (Eventually.of_forall k.nonneg),
      k.prob, ENNReal.ofReal_one]

lemma integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E) :
    (∫ g, f g ∂k.measure) = ∫ g, k.density g • f g ∂haarProb G := by
  rw [measure, integral_withDensity_eq_integral_toReal_smul
    k.continuous.measurable.ennreal_ofReal (by simp)]
  simp [k.nonneg]

end FejerKernel

namespace IsFejerApprox
variable {k : ℕ → FejerKernel G}

lemma tail (h : IsFejerApprox k) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    Tendsto (fun n => (k n).measure Uᶜ) atTop (𝓝 0) := by
  obtain ⟨V, hV, hVo, h1⟩ := mem_nhds_iff.mp hU
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  filter_upwards [h V (hVo.mem_nhds h1) δ (by simpa using hδ)] with n hn
  refine le_trans (measure_mono (compl_subset_compl.mpr hV)) ?_
  have mv := hVo.measurableSet.compl
  rw [FejerKernel.measure, withDensity_apply _ mv]
  calc
    _ ≤ ∫⁻ _ in Vᶜ, δ ∂haarProb G := setLIntegral_mono' mv
      (fun g hg => by simpa using ENNReal.ofReal_le_ofReal (hn g hg))
    _ ≤ δ := by
      rw [setLIntegral_const]
      exact mul_le_of_le_one_right' prob_le_one
    _ ≤ ε := hδε.le

/-- Uniform bound useful for indexed or even vector-type-indexed families.
Near 1, norm ≤ ε; globally ≤ C. -/
lemma small (h : IsFejerApprox k) {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : G → E), (∀ g, ‖f g‖ ≤ C) → (∀ g ∈ U, ‖f g‖ ≤ ε) →
        ‖∫ g, f g ∂(k n).measure‖ ≤ 2 * ε := by
  filter_upwards [h U hU (ε / (C+1)) (by positivity)] with n hn
  intro E _ _ f hc hu
  rw [(k n).integral_eq]
  have hki := (k n).integrable.mul_const ε
  refine (norm_integral_le_of_norm_le (hki.add (integrable_const ε)) ?_).trans ?_
  · filter_upwards with g
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((k n).nonneg g), Pi.add_apply]
    by_cases hg : g ∈ U
    · exact (mul_le_mul_of_nonneg_left (hu g hg) ((k n).nonneg g)).trans (by linarith)
    · have h' := (le_div_iff₀ (by positivity)).mp (hn g hg)
      refine (mul_le_mul_of_nonneg_left ((hc g).trans (by linarith : C ≤ C+1))
        ((k n).nonneg g)).trans (h'.trans ?_)
      exact le_add_of_nonneg_left (mul_nonneg ((k n).nonneg g) hε.le)
  · rw [integral_add' hki (integrable_const ε), integral_mul_const, (k n).prob]
    simp [two_mul]

lemma tendsto_integral (h : IsFejerApprox k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : G → E} (hf : Continuous f) :
    Tendsto (fun n => ∫ g, f g ∂(k n).measure) atTop (𝓝 (f 1)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let F : C(G, E) := ⟨fun g => f g - f 1, hf.sub continuous_const⟩
  have hU : {g | ‖F g‖ ≤ ε/3} ∈ 𝓝 (1 : G) :=
    F.continuous.norm.continuousAt (ge_mem_nhds (by simp [F]; positivity))
  filter_upwards [h.small hU (by positivity : 0 < ε/3) (norm_nonneg F)] with n hn
  have e := hn E (fun g => f g - f 1) F.norm_coe_le_norm (fun _ h => h)
  rw [integral_sub (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _)] at e
  rw [dist_eq_norm]
  simpa using lt_of_le_of_lt e (by linarith : 2 * (ε/3) < ε)

end IsFejerApprox

namespace FejerKernel
variable (k : FejerKernel G)

lemma poly_eq :
    k.poly = ∑ ρ ∈ k.indices, ρ.poly ((k.weight ρ : ℂ) • 1) := by
  ext g
  simp only [poly_apply, ContinuousMap.sum_apply, k.expansion g, UDual.poly_smul,
    ContinuousMap.smul_apply, UDual.poly_one_apply, smul_eq_mul, mul_assoc]

lemma poly_mem_trig : k.poly ∈ trig G := by
  rw [poly_eq]
  exact Submodule.sum_mem _ fun ρ _ => ρ.poly_mem_trig _

lemma fourier (ρ : UDual G) :
    ρ.fourier k.poly = (k.weight ρ : ℂ) • 1 := by
  rw [poly_eq]
  by_cases h : ρ ∈ k.indices
  · exact ρ.fourier_sum_poly_of_mem h (fun ρ => (k.weight ρ : ℂ) • 1)
  · rw [ρ.fourier_sum_poly_of_notMem h (fun ρ => (k.weight ρ : ℂ) • 1), k.weight_off h]
    simp

lemma integral_char (ρ : UDual G) :
    ∫ g, ρ.char g ∂k.measure = ρ.dim * (k.weight ρ : ℂ) := by
  have e := ρ.proj_apply (k.poly.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) 1
  rw [UDual.proj, k.fourier, ρ.poly_smul, ContinuousMap.smul_apply, ρ.poly_one_apply] at e
  rw [k.integral_eq, ← integral_inv_eq_self]
  have ne : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  simp only [UDual.char, URep.char_one, poly_apply, mul_one, smul_eq_mul] at e
  simp only [density_inv, Complex.real_smul]
  refine mul_left_cancel₀ ne (e.symm.trans ?_)
  ac_rfl

lemma weight_eq (ρ : UDual G) :
    k.weight ρ = (∫ g, ρ.char g ∂k.measure).re / ρ.dim := by
  have ne : (ρ.dim : ℝ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  simp [k.integral_char, ne]

lemma weight_le (ρ : UDual G) : k.weight ρ ≤ 1 := by
  rw [k.weight_eq]
  have pos : 0 < (ρ.dim : ℝ) := by exact_mod_cast ρ.dim_pos
  refine (div_le_one pos).mpr ((Complex.re_le_norm _).trans ?_)
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall ρ.urep.norm_char_le)).trans
    (by simp)

end FejerKernel

lemma IsFejerApprox.tendsto_weight {k : ℕ → FejerKernel G} (h : IsFejerApprox k)
    (ρ : UDual G) : Tendsto (fun n => (k n).weight ρ) atTop (𝓝 1) := by
  simp_rw [FejerKernel.weight_eq]
  have ne : (ρ.dim : ℝ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  have e := Complex.continuous_re.continuousAt.tendsto.comp
    (h.tendsto_integral ρ.urep.continuous_char)
  rw [URep.char_one] at e
  have e' := e.div_const (ρ.dim : ℝ)
  rw [Complex.natCast_re, show ρ.urep.dim = ρ.dim from rfl, div_self ne] at e'
  exact e'

end OAI.GroupTheory.Langlands
