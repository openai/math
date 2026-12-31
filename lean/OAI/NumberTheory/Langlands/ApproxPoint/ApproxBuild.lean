module

public import OAI.NumberTheory.Langlands.AutoApprox
import OAI.NumberTheory.Langlands.FastGL
import OAI.Analysis.Langlands.Barycenter
import OAI.NumberTheory.Langlands.LevelProj
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.HilbRep.Smoothing

/-!
# Building adelic smoothing
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ApproxPoint

open Analysis.Langlands LieTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL
open scoped FastGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

variable (n F) in
structure Step (U : Set (MGL n (Adele F))) where
  μ : Measure G
  probability : IsProbabilityMeasure μ
  K : Set G
  compact : IsCompact K
  sub : K ⊆ U
  ae_mem : ∀ᵐ g ∂μ, g ∈ K
  finite_mem {g} (hg : g ∈ K) : (MGL.finite g : G) ∈ levelK n F 1
  m : ℕ
  m_pos : 0 < m
  op (π : HilbRep G) : π →L[ℂ] π.ASmooth
  aVal_op (π : HilbRep G) (x) : π.aVal (op π x) = ∫ g, π.ρ g x ∂μ
  mem (π x) : op π x ∈ π.aLevel m
  preserves_fixed (π : HilbRep G) {x : π} {d : ℕ}
    (hx : ∀ k ∈ levelK n F d, π.ρ k x = x) : op π x ∈ π.aLevel d

attribute [instance] Step.probability

lemma nonempty (h : ∀ U ∈ 𝓝 1, Nonempty (Step F n U)) :
    Nonempty (AutoApprox n F) := by
  obtain ⟨s, hs⟩ := (𝓝 (1 : G)).exists_antitone_basis
  let S (i : ℕ) := (h _ (hs.mem i)).some
  have shrinks (U) (hU : U ∈ 𝓝 (1 : G)) : ∀ᶠ i in atTop, (S i).K ⊆ U := by
    obtain ⟨i, hi⟩ := hs.mem_iff.mp hU
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (S j).sub.trans ((hs.antitone hj).trans hi)
  refine ⟨{
    μ := fun i => (S i).μ
    probability := fun i => (S i).probability
    K := fun i => (S i).K
    compact := fun i => (S i).compact
    ae_mem := fun i => (S i).ae_mem
    shrinks := shrinks
    finite_mem := fun {i} => (S i).finite_mem
    m := fun i => (S i).m
    m_pos := fun i => (S i).m_pos
    op := fun π i => (S i).op π
    aVal_op := fun π i => (S i).aVal_op π
    mem := fun π i => (S i).mem π
    preserves_fixed := fun π i => (S i).preserves_fixed π
    tendsto := ?_
    tendsto_smooth := ?_
  }⟩
  · intro π x
    nth_rw 2 [← (show π.ρ 1 x = x by rw [map_one]; rfl)]
    exact Barycenter.tendsto_average (.id ℝ π) Function.injective_id
      (fun i => (S i).compact) (fun i => (S i).ae_mem)
      shrinks (π.continuous_ρ x) (fun i => (S i).aVal_op π x)
  · intro π v
    nth_rw 2 [← π.aρ_one v]
    rw [tendsto_subtype_rng]
    refine Barycenter.tendsto_average (π.arch.sVal.restrictScalars ℝ)
      (fun _ _ => HilbRep.Smooth.ext)
      (fun i => (S i).compact) (fun i => (S i).ae_mem)
      shrinks (π.continuous_aρ v).subtype_val ?_
    intro i
    change π.aVal _ = ∫ g, π.aVal (π.aρ g v) ∂_
    simp only [HilbRep.aVal_aρ, Step.aVal_op]


/-- A smoothing measure supported near the identity. -/
lemma bump {A : Type} [Group A] [TopologicalSpace A] [IsMatrixLie A]
    [MeasurableSpace A] [BorelSpace A]
    {U : Set A} (hU : U ∈ 𝓝 1) :
    ∃ (ν : Measure A) (S : Set A), IsProbabilityMeasure ν ∧ IsCompact S ∧ S ⊆ U ∧
      (∀ᵐ a ∂ν, a ∈ S) ∧
      ∀ π : HilbRep A, ∃ T : π →L[ℂ] π.Smooth, ∀ x,
        (T x).val = ∫ a, π.ρ a x ∂ν := by
  let μ : Measure A := Measure.haar
  obtain ⟨f, hf, hc, hS, hp, he⟩ := exists_smooth_nonneg_integral_one μ hU
  have hm := hf.continuous.measurable.ennreal_ofReal
  refine ⟨μ.withDensity _, _, ?_, hc, hS, (ae_withDensity_iff hm).mpr ?_, ?_⟩
  · have hi := hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),
      he, ENNReal.ofReal_one]
  · exact Eventually.of_forall fun a ha => subset_tsupport f (show f a ≠ 0 by
      intro e
      exact ha (by rw [e, ENNReal.ofReal_zero]))
  · intro π
    have hg : Smooth (fun a => (f a : ℂ)) := hf.clm Complex.ofRealCLM
    have hgc : HasCompactSupport (fun a => (f a : ℂ)) := hc.comp_left Complex.ofReal_zero
    refine ⟨π.smoothing μ (fun a => (f a : ℂ)), fun x => ?_⟩
    rw [π.val_smoothing μ hg hgc, π.op_apply (π.integrable_smul_ρ_compact μ hg.continuous hgc),
      integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [Complex.coe_smul, ENNReal.toReal_ofReal (hp _)]

local notation "A" => ArchGL n F

lemma arch_fixed (π : HilbRep G)
    {ν : Measure A} {x : π} {d : ℕ} (hx : x ∈ π.fixed (levelK n F d))
    (hi : Integrable (fun a => π.arch.ρ a x) ν) :
    (∫ a, π.arch.ρ a x ∂ν) ∈ π.fixed (levelK n F d) := by
  intro k hk
  rw [← (π.ρ k).integral_comp_comm hi]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  exact (π.finite_intertwines ⟨k, (mem_levelK_iff.mp hk).1⟩ a x).trans
    (congr_arg _ (hx k hk))

open MeasureTheory.Measure

/-- Convolve the image of a compactly supported probability on the right. -/
lemma conv {B H : Type} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    [Group H] [TopologicalSpace H] [ContinuousMul H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [IsProbabilityMeasure μ] {ν : Measure B} [IsProbabilityMeasure ν]
    {j : B → H} (hj : Continuous j) {s : Set H} {t : Set B} (hs : IsCompact s)
    (hm : ∀ᵐ x ∂μ, x ∈ s) (ht : IsCompact t) (hn : ∀ᵐ y ∂ν, y ∈ t) :
    ∃ η : Measure H, IsProbabilityMeasure η ∧
      (∀ᵐ g ∂η, g ∈ (fun p => p.1 * j p.2) '' (s ×ˢ t)) ∧
      ∀ π : HilbRep H, ∀ x : π, Integrable (fun a => π.ρ (j a) x) ν ∧
        ∫ k, π.ρ k (∫ a, π.ρ (j a) x ∂ν) ∂μ = ∫ g, π.ρ g x ∂η := by
  let f (p : H × B) := p.1 * j p.2
  have hf : Continuous f := continuous_fst.mul (hj.comp continuous_snd)
  have hae : ∀ᵐ p ∂μ.prod ν, p ∈ s ×ˢ t :=
    (quasiMeasurePreserving_fst.ae hm).and (quasiMeasurePreserving_snd.ae hn)
  refine ⟨_, (isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance,
    (ae_map_iff hf.measurable.aemeasurable ((hs.prod ht).image hf).measurableSet).mpr
      (hae.mono (fun _ hp => Set.mem_image_of_mem f hp)),
    fun π x => ?_⟩
  have hi : Integrable (fun a => π.ρ (j a) x) ν := by
    rw [← restrict_eq_self_of_ae_mem hn]
    exact ((π.continuous_ρ x).comp hj).continuousOn.integrableOn_compact ht
  refine ⟨hi, ?_⟩
  have hi' : Integrable (fun p => π.ρ (f p) x) (μ.prod ν) := by
    rw [← restrict_eq_self_of_ae_mem hae]
    exact ((π.continuous_ρ x).comp hf).continuousOn.integrableOn_compact (hs.prod ht)
  rw [integral_map hf.measurable.aemeasurable (π.continuous_ρ x).aestronglyMeasurable,
      integral_prod _ hi']
  exact integral_congr_ae (Eventually.of_forall fun k =>
    ((π.ρ k).integral_comp_comm hi).symm.trans
      (integral_congr_ae (Eventually.of_forall fun a => (π.ρ_mul k (j a) x).symm)))

lemma step (U : Set G) (hU : U ∈ 𝓝 1) : Nonempty (Step F n U) := by
  let f (p : G × A) := p.1 * ofArch p.2
  have hf : Continuous f := continuous_fst.mul (continuous_ofArch.comp continuous_snd)
  have hs : f ⁻¹' U ∈ 𝓝 ((1 : G), (1 : A)) := hf.continuousAt (by simpa [f])
  rw [nhds_prod_eq] at hs
  obtain ⟨V, hV, W, hW, hsub⟩ := mem_prod_iff.mp hs
  obtain ⟨m, hm, hl⟩ := exists_levelK hV
  obtain ⟨ν, S, hν, hS, hW', ha, hT⟩ := bump hW
  choose T hT using hT
  obtain ⟨μ, prob, ae, hc⟩ := conv continuous_ofArch (isCompact_levelK n F m)
    (ae_levelProb n F m) hS ha
  let K := (levelK n F m : Set G) ×ˢ S
  have hK : IsCompact K := (isCompact_levelK n F m).prod hS
  refine ⟨{
    μ := μ
    probability := prob
    K := f '' K
    compact := hK.image hf
    sub := Set.image_subset_iff.mpr ((Set.prod_mono hl hW').trans hsub)
    ae_mem := ae
    finite_mem := ?_
    m := m
    m_pos := hm
    op := fun π => (π.aLevel m).subtypeL.comp ((π.toLevel hm).comp (T π.arch))
    aVal_op := ?_
    mem := fun π x => (π.toLevel hm (T π.arch x)).property
    preserves_fixed := ?_
  }⟩
  · rintro _ ⟨⟨k, a⟩, ⟨hk, -⟩, rfl⟩
    change (MGL.finite (k * ofArch a)).val ∈ _
    have he := congrArg Subtype.val (finite_coe_finGL ⟨k, (mem_levelK_iff.mp hk).1⟩)
    change (MGL.finite k).val = k at he
    rw [map_mul, finite_ofArch, mul_one, he]
    exact levelK_le (one_dvd _) hk
  · intro π x
    change π.aVal (π.toLevel hm (T π.arch x)).val = _
    rw [π.aVal_toLevel, hT, π.levelProj_apply]
    exact (hc π x).2
  · intro π x d hx
    change π.aVal (π.toLevel hm (T π.arch x)).val ∈ π.fixed (levelK n F d)
    rw [π.aVal_toLevel, hT]
    exact π.levelProj_preserves m d (arch_fixed π hx (hc π x).1)

public theorem prove : HaveAutoApprox :=
  ⟨fun _ _ _ _ => nonempty step⟩

end OAI.NumberTheory.Langlands.ApproxPoint
