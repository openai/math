module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Law.Sharp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RecoveryClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Fill

/-!
# Analytic completion

Signal symmetries follow from profile symmetries.
The sharp bound with an extra measure follows using the same Young lemma for
iid increments (or one could discretize the measure and use the basic sharp
bound finitely many times, as in the manuscript).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Law

open Analysis.Langlands

open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped NNReal ENNReal Topology

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

open Profile (WTendsto WLowerSemicontinuous)
variable {E : Profile G → ℝ≥0∞} {f g k : Profile G}

/-- Convert a function on profiles to one on signals. -/
def cost (E : Profile G → ℝ≥0∞) (f : TimeGroup G → ℝ) : ℝ≥0∞ :=
  ⨅ (hi : IsSignal f) (hn : 0 ≤ f), E (Profile.mk f hi hn).profile

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
theorem cost_profile (f : Profile G) : cost E f = E f.profile := by
  unfold cost
  exact le_antisymm (iInf₂_le f.isSignal f.nonneg)
    (le_iInf₂ fun _ _ ↦ show E f.profile ≤ E f.profile from le_rfl)

attribute [local irreducible] cost

namespace Regular
variable (he : Regular E)
include he

theorem cost_zero : cost E 0 = 0 := by
  rw [← Profile.coe_zero, cost_profile, Profile.profile_zero, he.zero]

theorem cost_smul (c : ℝ≥0) (f : Profile G) :
    cost E (c • f : Profile G) = (c : ℝ≥0∞)^2 * cost E f := by
  rw [cost_profile, cost_profile, Profile.profile_smul, he.smul]

theorem cost_lsc : WLowerSemicontinuous (fun f : Profile G ↦ cost E f) := by
  simp_rw [cost_profile]
  exact fun _ _ hv ↦ he.lsc hv.profile

theorem cost_check (f : Profile G) : cost E f.check = cost E f := by
  have e : f.check.profile = f.profile.dual := by
    simp only [Profile.profile, Profile.dual, Profile.weight_check, Profile.weight_weight]
    norm_num
  rw [cost_profile, cost_profile, e, he.dual]

theorem cost_left (f : Profile G) (z : TimeGroup G) : cost E (f.left z) = cost E f := by
  let c : ℝ≥0 := ⟨Real.exp (z.1.toAdd / 2), (Real.exp_pos _).le⟩
  have e : (f.left z).profile = c • (f.profile.zoom z) := by
    let d : ℝ≥0 := ⟨(scale z)⁻¹, inv_nonneg.mpr (scale_pos z).le⟩
    change _ = c • d • f.profile.left z
    rw [Profile.profile, Profile.weight_left, Profile.profile]
    rw [smul_smul]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]
    change _ = Real.exp (z.1.toAdd / 2) * (Real.exp z.1.toAdd)⁻¹
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have ec : (c : ℝ)^2 = scale z := by
    change Real.exp _ ^ 2 = Real.exp _
    rw [sq, ← Real.exp_add, add_halves]
  rw [cost_profile, cost_profile, e, he.smul, he.zoom, ← mul_assoc,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow c.coe_nonneg,
    ec, ← ENNReal.ofReal_mul (scale_pos z).le, mul_inv_cancel₀ (scale_pos z).ne',
    ENNReal.ofReal_one, one_mul]

theorem cost_right (f : Profile G) (z : TimeGroup G) : cost E (f.right z) = cost E f := by
  rw [← he.cost_check, Profile.check_right, he.cost_left, he.cost_check]

variable [T2Space G] [SecondCountableTopology G]

theorem cost_sharp (hk : cost E k ≠ ∞) (hg : cost E g ≠ ∞) (f : Profile G) :
    Young (cost E (f + k.convolve g : Profile G)) (cost E f) (cost E k * cost E g) := by
  simp only [cost_profile, Profile.profile_add, Profile.profile_convolve] at *
  exact he.sharp hk hg

theorem cost_conv (hk : cost E k ≠ ∞) (hg : cost E g ≠ ∞) :
    cost E (k.convolve g) ≤ cost E k * cost E g := by
  have h := he.cost_sharp hk hg 0
  rw [zero_add, Profile.coe_zero, he.cost_zero] at h
  exact h.zero

private theorem cost_average (hk : cost E k ≠ ∞) (hg : cost E g ≠ ∞)
    (ν : Measure (TimeGroup G)) [IsProbabilityMeasure ν]
    (hs : ∃ K, IsCompact K ∧ ν Kᶜ = 0) (v : Profile G)
    (hv : v.toFun = measConv ν (k.convolve g)) :
    cost E v ≤ cost E k * cost E g := by
  have h : Samples ν (k.convolve g).left v := by
    refine ⟨fun _ ↦ .left .const tendsto_id, (k.convolve g).measurable.comp
      (measurable_fst.inv.mul measurable_snd), ?_, ?_⟩
    · obtain ⟨K, hK, hk⟩ := hs
      obtain ⟨b, hb⟩ := (k.convolve g).bdd_left_compact hK
      exact ⟨b, (show ∀ᵐ z ∂ν, z ∈ K from hk).mono hb⟩
    · rw [hv]; intro; rfl
  have hstep : StepBound ν (k.convolve g).left (fun x ↦ cost E x) (fun _ ↦ True)
      (cost E k * cost E g) 0 := by
    intro f _ a d ha hd
    rw [mul_zero, add_zero]
    apply (lintegral_mono (g := fun _ ↦ _) _).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    intro z
    have hd' : cost E (d • k.left z : Profile G) ≠ ∞ := by
      rw [he.cost_smul, he.cost_left]
      finiteness
    have hy := he.cost_sharp hd' hg f
    rw [he.cost_smul, he.cost_left, mul_assoc, Profile.smul_convolve,
      ← Profile.left_convolve] at hy
    exact hy.step ha hd
  have hy := h.young he.cost_lsc hstep (fun _ _ _ _ ↦ trivial) (f := 0) trivial (by simp)
  rw [zero_add, Profile.coe_zero, he.cost_zero] at hy
  exact hy.zero

theorem cost_measure (hk : cost E k ≠ ∞) (hg : cost E g ≠ ∞)
    (ν : Measure (TimeGroup G)) [IsFiniteMeasure ν]
    (hs : ∃ K, IsCompact K ∧ ν Kᶜ = 0) :
    cost E (measConv ν (k.convolve g)) ≤ ν univ ^ 2 * cost E k * cost E g := by
  by_cases h : ν univ = 0
  · have hz : measConv ν (k.convolve g) = 0 := by
      ext; rw [measConv_apply, Measure.measure_univ_eq_zero.mp h, integral_zero_measure]; rfl
    rw [hz, he.cost_zero]
    exact bot_le
  let μ := (ν univ)⁻¹ • ν
  have : IsProbabilityMeasure μ := ⟨ENNReal.inv_mul_cancel h (measure_ne_top _ _)⟩
  have hs' : ∃ K, IsCompact K ∧ μ Kᶜ = 0 := by
    obtain ⟨K, hK, hk⟩ := hs
    exact ⟨K, hK, by simp [μ, hk]⟩
  let v : Profile G := ⟨_, (k.convolve g).isSignal.measConv hs',
    measConv_nonneg _ (k.convolve g).nonneg⟩
  have heq : measConv ν (k.convolve g) = ((ν univ).toNNReal • v : Profile G).toFun := by
    have hm : (ν univ) • μ = ν := by
      unfold μ; rw [ smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]
    ext
    rw [measConv_apply]
    conv_lhs => rw [← hm, integral_smul_measure]
    rfl
  rw [heq, he.cost_smul, ENNReal.coe_toNNReal (measure_ne_top _ _), mul_assoc]
  exact mul_le_mul_right (he.cost_average hk hg μ hs' v rfl) _

end Regular

variable [T2Space G] [SecondCountableTopology G]

theorem Regular.semienergy (he : Regular E)
    {h : ℝ → Profile G → ℝ≥0∞} (ha : HasAffineHeight h (cost E))
    (hs : ∀ w, ∃ c p, RecoveryInput w (h w) c p) :
    Semienergy (cost E) where
  congr_ae {f g} hf hf' hg hg' h :=
    he.cost_lsc.congr ((Profile.dist_eq_zero_iff ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩).mpr h)
  zero := he.cost_zero
  smul hf hf' c := he.cost_smul c ⟨_, hf, hf'⟩
  mul_left {f} hf hf' z := by
    rw [← inv_inv z]
    exact he.cost_left ⟨f, hf, hf'⟩ z⁻¹
  mul_right {f} hf hf' z := by
    rw [← inv_inv z]
    exact he.cost_right ⟨f, hf, hf'⟩ z⁻¹
  inv hf hf' := he.cost_check ⟨_, hf, hf'⟩
  lsc hK u f hf hf' hfK hu ht := by
    let v (n) : Profile G := ⟨u n, (hu n).1, (hu n).2.1⟩
    have hv : Tendsto v atTop (𝓝 ⟨f, hf, hf'⟩) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp only [Profile.dist_eq]
      exact ht
    exact he.cost_lsc.le_liminf (.of_compact hK hv hfK (.of_forall fun n ↦ (hu n).2.2))
  conv hf hf' ef hg hg' eg :=
    he.cost_conv (k := ⟨_, hf, hf'⟩) (g := ⟨_, hg, hg'⟩) ef eg
  measure_conv hf hf' ef hg hg' eg ν _ hs :=
    he.cost_measure (k := ⟨_, hf, hf'⟩) (g := ⟨_, hg, hg'⟩) ef eg ν hs
  submodular f g w hw := by
    have h' {x} (hx : x ≤ f ⊔ g) := ha x w ((Profile.mass_le_mass hx).trans_lt hw)
    rw [← h' le_rfl, ← h' le_sup_left, ← h' le_sup_right,
      ← h' (show f ⊓ g ≤ _ from inf_le_left.trans le_sup_left)]
    obtain ⟨_, _, hi⟩ := hs w
    exact hi.submod_one hw
  add_conv hu hu' _ hf hf' ef hg hg' eg :=
    (he.cost_sharp (k := ⟨_, hf, hf'⟩) (g := ⟨_, hg, hg'⟩) ef eg ⟨_, hu, hu'⟩).sqrt_le

theorem theory : Theory.{u} where
  heightLaw {G} _ _ _ _ _ _ _ _ {h J} hs hr := by
    let : RecoveryTheory.{u} := recoveryTheory
    have ha : HasAffineHeight h (cost (relax J)) := by
      intro f w hw
      rw [energyHeight, cost_profile, Profile.profile_signal]
      exact hs.relax_affine hw
    have he := (hs.regular hr).semienergy ha hs.input
    exact ⟨_, ⟨hs.lsc, hs.recover, ha, he, he.isEnergy⟩, fun f hf ↦ by
      rw [cost_profile, Profile.profile_signal, hs.relax_eq hf]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Law
