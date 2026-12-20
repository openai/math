module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Amp

open MeasureTheory Set TopologicalSpace

variable {Ω Z T : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
variable [TopologicalSpace T] [SecondCountableTopology T]
variable {μ : Measure Ω} [IsFiniteMeasure μ]


open Filter Topology

private theorem seq_condition
    {obs : Ω → Z} (hobs : Measurable obs)
    {f : ℕ → Ω → ℝ} {g : ℕ → Z → ℝ}
    (hf : ∀ n, 0 ≤ᵐ[μ] f n) (hif : ∀ n, Integrable (f n) μ)
    (hg : ∀ n, Measurable (g n))
    (hig : ∀ n, Integrable (fun ω => g n (obs ω)) μ)
    (he : ∀ n s, MeasurableSet s →
      ∫ ω in obs ⁻¹' s, f n ω ∂μ ≤ ∫ ω in obs ⁻¹' s, g n (obs ω) ∂μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, (∀ n, δ ≤ f n ω) → ∃ ε > 0, ∀ n, ε ≤ g n (obs ω) := by
  let bad : Set Ω := {ω | (∀ n, δ ≤ f n ω) ∧ ∀ ε > 0, ∃ n, g n (obs ω) < ε}
  suffices hh : μ bad = 0 by
    rw [ae_iff]
    push Not
    exact hh
  have bound (ε : ℝ) (hε : 0 < ε) :
      ENNReal.ofReal δ * μ bad ≤ ENNReal.ofReal ε * μ univ := by
    let small := fun n => {z | g n z < ε}
    let e := disjointed small
    let d := fun n => obs ⁻¹' e n
    have hemeas (n) : MeasurableSet (e n) :=
      MeasurableSet.disjointed (fun k => measurableSet_lt (hg k) measurable_const) n
    have hdmeas (n) : MeasurableSet (d n) := hobs (hemeas n)
    have hd : Pairwise (Function.onFun Disjoint d) :=
      fun _ _ ne => (disjoint_disjointed small ne).preimage obs
    have hcover : bad ⊆ ⋃ n, {ω | δ ≤ f n ω} ∩ d n := by
      intro ω h
      have hm : obs ω ∈ ⋃ n, e n := by
        dsimp only [e]
        rw [iUnion_disjointed]
        exact mem_iUnion.mpr (h.2 ε hε)
      obtain ⟨n, hn⟩ := mem_iUnion.mp hm
      exact mem_iUnion.mpr ⟨n, h.1 n, hn⟩
    calc
      _ ≤ ENNReal.ofReal δ * ∑' n, μ ({ω | δ ≤ f n ω} ∩ d n) :=
        mul_le_mul' le_rfl ((measure_mono hcover).trans (measure_iUnion_le _))
      _ ≤ ENNReal.ofReal ε * ∑' n, μ (d n) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro n
        have hle : δ * (μ ({ω | δ ≤ f n ω} ∩ d n)).toReal ≤ ε * (μ (d n)).toReal := by
          rw [← Measure.restrict_apply' (hdmeas n), mul_comm ε]
          refine (mul_meas_ge_le_integral_of_nonneg
            (ae_restrict_of_ae (hf n)) (hif n).restrict _).trans ?_
          refine (he n (e n) (hemeas n)).trans ?_
          have hx : ∀ ω ∈ d n, g n (obs ω) ≤ ε :=
            fun _ hh => le_of_lt (disjointed_subset small n hh)
          simpa only [setIntegral_const, smul_eq_mul, Measure.real] using
            setIntegral_mono_on (hig n).integrableOn
              (integrable_const ε).integrableOn (hdmeas n) hx
        simpa only [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_mul hε.le,
          ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hle
      _ ≤ _ := by
        rw [← measure_iUnion hd hdmeas]
        exact mul_le_mul' le_rfl (measure_mono (subset_univ _))
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * μ univ) (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous (fun ε => ENNReal.ofReal (ε * (μ univ).toReal)) :=
      ENNReal.continuous_ofReal.comp (continuous_id.mul continuous_const)
    simpa [ContinuousWithinAt, ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ht.continuousWithinAt (x := 0) (s := Ioi 0)
  have hle := ge_of_tendsto ht (eventually_nhdsWithin_of_forall bound)
  exact (mul_eq_zero.mp (le_antisymm hle bot_le)).resolve_left
    (ENNReal.ofReal_pos.mpr hδ).ne'


/-- A nonnegative continuous random field `f` with observed conditional
mean ≤ `g` a.s. vanishes wherever `g` vanishes. Comparison only needed at
parameters in a dense set. -/
theorem zero_condition
    {obs : Ω → Z} (hobs : Measurable obs)
    {f : Ω → T → ℝ} {g : Z → T → ℝ}
    (hf : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ f ω t)
    (hcf : ∀ᵐ ω ∂μ, Continuous (f ω))
    (hcg : ∀ᵐ ω ∂μ, Continuous (g (obs ω)))
    {D : Set T} (hD : Dense D)
    (hif : ∀ t ∈ D, Integrable (fun ω => f ω t) μ)
    (hg : ∀ t ∈ D, Measurable (fun z => g z t))
    (hig : ∀ t ∈ D, Integrable (fun ω => g (obs ω) t) μ)
    (he : ∀ t ∈ D, ∀ s, MeasurableSet s →
      ∫ ω in obs ⁻¹' s, f ω t ∂μ ≤ ∫ ω in obs ⁻¹' s, g (obs ω) t ∂μ) :
    ∀ᵐ ω ∂μ, ∀ t, g (obs ω) t = 0 → f ω t = 0 := by
  obtain ⟨B, hBc, hBne, hB⟩ := exists_countable_basis T
  have := hBc.to_subtype
  let P (U : B) (δ : ℚ) (ω : Ω) : Prop :=
    0 < δ → (∀ t ∈ U.val, (δ:ℝ) ≤ f ω t) → ∀ t ∈ U.val, g (obs ω) t ≠ 0
  have good (U : B) (δ : ℚ) : ∀ᵐ ω ∂μ, P U δ ω := by
    rcases le_or_gt δ 0 with hd|hd
    · exact Eventually.of_forall fun _ h => (h.not_ge hd).elim
    have hopen := hB.isOpen U.property
    have hne : U.val.Nonempty := nonempty_iff_ne_empty.mpr fun heq => hBne (heq ▸ U.property)
    have : Nonempty ↥(D ∩ U.val) :=
      (show (D ∩ U.val).Nonempty from by
        obtain ⟨x,hx⟩ := hD.exists_mem_open hopen hne
        exact ⟨x,hx⟩).to_subtype
    let x := denseSeq ↥(D ∩ U.val)
    have sg := seq_condition hobs
      (f := fun n ω => f ω (x n)) (g := fun n z => g z (x n))
      (fun n => hf.mono fun _ h => h _)
      (fun n => hif _ (x n).property.1)
      (fun n => hg _ (x n).property.1)
      (fun n => hig _ (x n).property.1)
      (fun n => he _ (x n).property.1)
      (show (0 : ℝ) < δ by exact_mod_cast hd)
    filter_upwards [sg, hcg] with ω h hc
    intro _ hfU t ht hz
    obtain ⟨ε,hε,hx⟩ := h (fun n => hfU _ (x n).property.2)
    have allx (y : ↥(D ∩ U.val)) : ε ≤ g (obs ω) y :=
      (denseRange_denseSeq _).induction_on y
        (isClosed_le continuous_const (hc.comp continuous_subtype_val)) hx
    obtain ⟨y,hy,hUy,hgy⟩ := hD.exists_mem_open
      (hopen.inter (show IsOpen {y | g (obs ω) y < ε} from isOpen_lt hc continuous_const))
      ⟨t,ht,lt_of_eq_of_lt hz hε⟩
    exact (show g _ y < ε from hgy).not_ge (allx ⟨y,hy,hUy⟩)
  have allgood : ∀ᵐ ω ∂μ, ∀ U δ, P U δ ω :=
    ae_all_iff.mpr fun U => ae_all_iff.mpr (good U)
  filter_upwards [allgood, hf, hcf] with ω h h0 hc
  intro t hz
  by_contra hn
  obtain ⟨δ, hd, hd'⟩ := exists_rat_btwn (lt_of_le_of_ne (h0 t) (Ne.symm hn))
  obtain ⟨U,hu,ht,hfU⟩ := hB.exists_subset_of_mem_open
    (show t ∈ {t | (δ : ℝ) < f ω t} from hd') (isOpen_lt continuous_const hc)
  exact h ⟨U,hu⟩ δ (by exact_mod_cast hd) (fun _ h' => le_of_lt (hfU h')) t ht hz

end OAI.NumberTheory.BSD.Amp
