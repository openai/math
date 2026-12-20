module

public import OAI.NumberTheory.HeckeWeil.Prism.Kernel

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open MeasureTheory Filter Topology Real T OAI.NumberTheory.Transcendence.Tensor ProbabilityTheory
open scoped RealInnerProductSpace

/-- Basic density and measure API. -/
class KernelAPI : Prop where
  scaled_nonneg (q s r) : 0 ≤ scaled q s r
  scaled_le_starBeta (q s r) : scaled q s r ≤ starBeta r
  scaled_anti (s) : AntitoneOn (scaled 0 s) (Set.Ioi 0)
  scaled_cont (q s) : ContinuousOn (scaled q s) (Set.Ioi 0)
  scaled_cont_full : ContinuousOn (fun p : ℝ × ℝ => scaled 0 p.1 p.2) {p | 0 < p.2}
  scaled_limit (r) : Tendsto (fun s => scaled 0 s r) (𝓝 0) (𝓝 (starBeta r))
  beta_nonneg (q r) : 0 ≤ beta q r
  measurable_scaled (q s) : Measurable (scaled q s)
  measurable_kernel (q s) : Measurable (kernel q s)
  measurable_slice (q s τ) : Measurable (slice q s τ)
  measurable_betaSite (q) : Measurable (betaSite q)

  volume_site : volume =
    Measure.map (fun z : ℝ × Plane => WithLp.toLp 2 z) (volume.prod volume)
  flux_scale (q) {s} (h : 0 < s) :
    Measure.map (s • ·) (flux q s) = ENNReal.ofReal s • bose q

  bose_split {q} (hq : 0 < q) :
    bose q + flux 0 q = bose 0
  flux_split {q} (hq : 0 < q) {s} (hs : 0 < s) :
    flux q s + flux 0 (q * s) = flux 0 s
  bose_integrableOn (q) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x => 1 + ‖x‖) {x | r ≤ ‖x‖} (bose q)
  bose_integrable {q} (hq : 0 < q) : Integrable (fun x => 1 + ‖x‖) (bose q)
  bose_PL0 (q) {f : PL Site} (hz : f =ᶠ[𝓝 0] 0) : Integrable f (bose q)
  bose_PL {q} (hq : 0 < q) (f : PL Site) : Integrable f (bose q)
  lens_finite {q s τ} (h : scope q s τ) : IsFiniteMeasure (lens q s τ)
  spectrum_finite {q s τ} (h : scope q s τ) : IsFiniteMeasure (spectrum q s τ)
  spectrum_integrable {q s τ} (h : scope q s τ) (f : PL ℝ)
      (hf : s = 0 → ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Integrable (fun x => f x ^ 2) (spectrum q s τ)

  spectrum_star (τ) :
    spectrum 0 0 τ = volume.withDensity fun x =>
      ENNReal.ofReal (1 / (2 * ((x ^ 2 + τ ^ 2) ^ (3 / 2 : ℝ))))

  spectrum_shift {q s τ} (h : scope q s τ) (c : ℝ) :
    spectrum q s τ {c} = 0

  bose_hinge {q} (u : Site) {a} (h : 0 < a ∨ 0 < q ∧ 0 ≤ a) :
    (∫ x, (⟪u, x⟫ - a)⁺ ∂bose q) = ‖u‖ * log (partition q (a / ‖u‖))

  partition_full {a} (ha : 0 < a) : partition 0 a = (1 - exp (-a))⁻¹
  partition_zero {q} (hq : 0 < q) : partition q 0 = q

  lens_mass {q s τ} (h : scope q s τ) :
    (lens q s τ).real Set.univ = if s = 0 then τ⁻¹ ^ 2 else s ^ 2 * occVar q (s * τ)

  bose_hom {q} (hq : 0 < q) (f : PL Site) (h : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = c * f x) :
    (∫ x, f x ∂bose q) = sqrt (2 * π) * (∫ x, f x ∂stdGaussian Site) * log q

attribute [fun_prop] KernelAPI.measurable_scaled KernelAPI.measurable_kernel
  KernelAPI.measurable_slice KernelAPI.measurable_betaSite

-- See OAI.NumberTheory.ExtendedRiemannHypothesis/Pressure/Mask/Integrable
lemma PL.integrable_bose [KernelAPI] (f : PL Site) (hz : ∀ᶠ p in 𝓝 0, f p = 0) (t : ℕ) :
    Integrable f (bose t) := KernelAPI.bose_PL0 t hz

lemma PL.integrable_excess [KernelAPI] {f g : PL Site} (h : f 0 < g 0) (t : ℕ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) :=
  ((f - g) ⊔ 0).integrable_bose ((persist h).mono fun _ hp =>
    posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)) t

variable [KernelAPI]

lemma Trial.spectrum_le (q s τ) : spectrum q s τ ≤ spectrum 0 0 τ := by
  apply Measure.map_mono
  · apply withDensity_mono
    refine .of_forall fun z => ENNReal.ofReal_le_ofReal ?_
    unfold slice kernel
    exact (KernelAPI.scaled_le_starBeta ..).trans_eq (by simp [scaled])
  · fun_prop

end OAI.NumberTheory.HeckeWeil.Prism
