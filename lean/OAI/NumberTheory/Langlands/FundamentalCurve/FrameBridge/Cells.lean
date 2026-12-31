module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Instances.CantorSet

/-! # Cantor coding and passing integrals to limits via cells -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open TopologicalSpace Set Filter MeasureTheory
open scoped Topology

/-- Present a compact label support by a Cantor code, with measurable encoder. -/
theorem exists_cantor_code {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set Y} (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ (decode : (ℕ → Bool) → Y) (encode : Y → ℕ → Bool),
      Continuous decode ∧ Measurable encode ∧ (∀ x, decode x ∈ s) ∧
      ∀ y ∈ s, decode (encode y) = y := by
  let := metrizableSpaceMetric Y
  have : Nonempty s := hne.to_subtype
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  obtain ⟨f, fc, fs⟩ := exists_nat_bool_continuous_surjective_of_compact s
  let h : (ℕ → Bool) → ℝ := fun b => cantorSetHomeomorphNatToBool.symm b
  have hc : Continuous h := continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous
  have hi : Function.Injective h :=
    Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective
  have hmin (y : s) : ∃ b, f b = y ∧ ∀ c, f c = y → h b ≤ h c :=
    (isClosed_eq fc continuous_const).isCompact.exists_isMinOn (fs y) hc.continuousOn
  choose g hg gl using hmin
  have gm : Measurable (h ∘ g) := by
    apply measurable_of_Iic
    intro t
    have e : (h ∘ g) ⁻¹' Iic t = f '' {x | h x ≤ t} := by
      ext y
      refine ⟨fun l => ⟨g y,l,hg y⟩, ?_⟩
      rintro ⟨x,hx,hxy⟩
      exact (gl _ x hxy).trans hx
    rw [e]
    exact ((isClosed_le hc continuous_const).isCompact.image fc).isClosed.measurableSet
  have gm' : Measurable g := (hc.isClosedEmbedding hi).measurableEmbedding.measurable_comp_iff.mp gm
  have y0 := Classical.choice (inferInstance : Nonempty s)
  classical
  let q : Y → s := fun y => if h : y ∈ s then ⟨y, h⟩ else y0
  refine ⟨fun b => f b, g ∘ q, continuous_subtype_val.comp fc, gm'.comp ?_,
    fun b => (f b).2, fun y hy => ?_⟩
  · have eq : (fun y => (q y).val) = s.piecewise id (fun _ => y0.val) := by
      ext y
      by_cases hy : y ∈ s <;> simp [hy,q]
    unfold q
    exact Measurable.subtype_mk (f := fun y => (q y).val) (by
      rw [eq]
      exact measurable_id.piecewise hs.measurableSet measurable_const)
  · simp [hg,q,hy]

variable {Y Z I : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace Z] {l : Filter I}

/-- Joint laws in the diagonal step are naturally known on a cell system
(Cantor cylinders times arbitrary events on the reference factors). Against continuous
tests, possibly with moving parameter, we get convergence also restricted to any
cell; one compact carries all the laws. -/
theorem integral_limit_cells {C : Set (Set Y)} (cm : ∀ s ∈ C, MeasurableSet s)
    (ci : ∀ s ∈ C, ∀ t ∈ C, s ∩ t ∈ C)
    (cn : ∀ y, ∀ s ∈ 𝓝 y, ∃ t ∈ C, t ∈ 𝓝 y ∧ t ⊆ s)
    {K : Set Y} (hc : IsCompact K)
    {μ : I → Measure Y} {ν : Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν]
    (hμ : ∀ i, ∀ᵐ y ∂μ i, y ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hm : ∀ s ∈ C, Tendsto (fun i => (μ i).real s) l (𝓝 (ν.real s)))
    {a : I → Z} {z : Z} (ha : Tendsto a l (𝓝 z))
    {f : Z × Y → ℝ} (hf : Continuous f)
    {s} (hs : s ∈ C) :
    Tendsto (fun i => ∫ y in s, f (a i, y) ∂μ i) l (𝓝 (∫ y in s, f (z, y) ∂ν)) := by
  classical
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hp : 0 < ε/3 := by positivity
  have h (y : Y) : ∃ t ∈ C, t ∈ 𝓝 y ∧
      ∀ᶠ p in 𝓝 z, ∀ x ∈ t, dist (f (p,x)) (f (z,y)) ≤ ε/3 := by
    have h := hf.continuousAt (x := (z,y)) (Metric.closedBall_mem_nhds _ hp)
    rw [nhds_prod_eq] at h
    obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp h
    obtain ⟨t,ht,ty,tv⟩ := cn y v hv
    exact ⟨t,ht,ty,mem_of_superset hu (fun p hpu x hx => h ⟨hpu,tv hx⟩)⟩
  choose t tc tn th using h
  have cover (w : Finset Y) : ∃ g : Y → ℝ,
      (∀ ρ : Measure Y, [IsFiniteMeasure ρ] → Integrable g ρ) ∧
      (∀ b ∈ C, Tendsto (fun i => ∫ x in b, g x ∂μ i) l (𝓝 (∫ x in b, g x ∂ν))) ∧
      ∀ᶠ p in 𝓝 z, ∀ y ∈ w, ∀ x ∈ t y, dist (f (p,x)) (g x) ≤ ε/3 := by
    induction w using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp [tendsto_const_nhds]⟩
    | @insert y w _ ih =>
      obtain ⟨g,gi,gt,gp⟩ := ih
      let q x := f (z,y) - g x
      have qi (ρ : Measure Y) [IsFiniteMeasure ρ] : Integrable q ρ :=
        (integrable_const _).sub (gi ρ)
      let k := (t y).indicator q
      have ki (ρ : Measure Y) [IsFiniteMeasure ρ] : Integrable k ρ :=
        (qi ρ).indicator (cm _ (tc y))
      refine ⟨fun x => g x + k x, fun ρ _ => (gi ρ).add (ki ρ), ?_, ?_⟩
      · intro b hb
        have eq (ρ : Measure Y) [IsFiniteMeasure ρ] :
            (∫ x in b, (g x + k x) ∂ρ) =
              (∫ x in b, g x ∂ρ) + (ρ.real (b ∩ t y) * f (z,y) - ∫ x in b ∩ t y, g x ∂ρ) := by
          rw [integral_add (gi _) (ki _), setIntegral_indicator (cm _ (tc y))]
          unfold q
          rw [integral_sub (integrable_const _) (gi _), setIntegral_const, smul_eq_mul]
        simp only [eq]
        have bt := ci b hb _ (tc y)
        exact (gt b hb).add (((hm _ bt).mul tendsto_const_nhds).sub (gt _ bt))
      · filter_upwards [gp,th y] with p hpw hpy a ha x hx
        by_cases hxy : x ∈ t y
        · simpa [k,q,hxy] using hpy x hxy
        · rcases Finset.mem_insert.mp ha with rfl|ha
          · contradiction
          · simpa [k,hxy] using hpw a ha x hx
  obtain ⟨w,hw⟩ := hc.elim_finite_subcover (fun y => interior (t y))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (tn x)⟩)
  obtain ⟨g,gi,gt,gp⟩ := cover w
  have bound : ∀ᶠ p in 𝓝 z, ∀ (ρ : Measure Y) [IsProbabilityMeasure ρ],
      (∀ᵐ y ∂ρ, y ∈ K) →
        dist (∫ x in s, f (p,x) ∂ρ) (∫ x in s, g x ∂ρ) ≤ ε/3 := by
    filter_upwards [gp] with p h ρ hρ hk
    have d : ∀ᵐ x ∂(ρ.restrict s), ‖f (p,x) - g x‖ ≤ ε/3 := by
      filter_upwards [ae_restrict_of_ae hk] with x hx
      obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hw hx)
      exact h y hy x (interior_subset hx)
    have fi : Integrable (fun x => f (p,x)) (ρ.restrict s) := by
      apply ((integrable_const (ε/3)).add (gi _).norm).mono'
        ((hf.comp (by fun_prop)).aestronglyMeasurable)
      filter_upwards [d] with x hx
      exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hx _)
    rw [dist_eq_norm, ← integral_sub fi (gi _)]
    refine (norm_integral_le_of_norm_le_const d).trans ?_
    rw [measureReal_restrict_apply_univ]
    exact mul_le_of_le_one_right hp.le measureReal_le_one
  filter_upwards [ha.eventually bound, Metric.tendsto_nhds.mp (gt s hs) _ hp] with i hi hg
  have hn := bound.self_of_nhds _ hν
  rw [dist_comm] at hn
  exact (dist_triangle4 _ (∫ x in s, g x ∂μ i) (∫ x in s, g x ∂ν) _).trans_lt (by
    rw [show ε = (ε/3 + ε/3) + ε/3 by ring]
    exact add_lt_add_of_lt_of_le
      (add_lt_add_of_le_of_lt (hi _ (hμ i)) hg) hn)

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
