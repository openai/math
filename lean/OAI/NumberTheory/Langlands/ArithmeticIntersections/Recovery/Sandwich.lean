module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Optimization
public import OAI.NumberTheory.Langlands.Profile.Conv

/-!
# From local comparison to Jordan representatives

In a chain controlled across local translations (even for one-sided time),
at continuity points of the mass we get continuous upper and lower sandwiches.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped NNReal ENNReal Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {h : Profile G → ℝ≥0∞} {w : ℝ} {c p : TimeGroup G → ℝ≥0} {R : G → G → Prop}

namespace Recovery
variable {x y : Profile G}

private theorem le_of_ae (hx : Continuous x) (hy : Continuous y)
    (h : x.toFun ≤ᵐ[kappa G] y.toFun) : x ≤ y := by
  have he : x.toFun ⊓ y.toFun = x.toFun :=
    Measure.eq_of_ae_eq (h.mono fun _ hp ↦ inf_eq_left.mpr hp) (hx.inf hy) hx
  exact inf_eq_left.mp (Profile.coe_injective he)

private theorem of_envelopes
    {B : Profile G} (hB : Continuous B) (hx : x ≤ B)
    (L U : ℕ → Profile G)
    (hL : ∀ n, Continuous (L n)) (hU : ∀ n, Continuous (U n))
    (hL' : ∀ n, (L n).toFun ≤ᵐ[kappa G] x.toFun) (hU' : ∀ n, x.toFun ≤ᵐ[kappa G] (U n).toFun)
    (hR : ∀ n, LabelRespect R (L n))
    (hLlim : Tendsto (fun n ↦ (L n).mass) atTop (𝓝 x.mass))
    (hUlim : Tendsto (fun n ↦ (U n).mass) atTop (𝓝 x.mass)) :
    ∃ y ≤ B, LabelRespect R y ∧ y.Jordan ∧ dist y x = 0 := by
  have hLB (n) : L n ≤ B := le_of_ae (hL n) hB ((hL' n).trans (.of_forall hx))
  have hb : BddAbove (range L) := ⟨B, forall_mem_range.mpr hLB⟩
  let y := Profile.countSup L hb
  let z := Profile.countInf U
  have hy : y.toFun ≤ᵐ[kappa G] x.toFun := Profile.countSup_le_ae hL'
  have hz : x.toFun ≤ᵐ[kappa G] z.toFun := Profile.ae_le_countInf hU'
  have hmy : y.mass = x.mass := le_antisymm (Profile.mass_le_mass_ae hy)
    (le_of_tendsto hLlim (.of_forall fun n ↦ Profile.mass_le_mass (Profile.le_countSup L hb n)))
  have hmz : x.mass = z.mass := le_antisymm (Profile.mass_le_mass_ae hz)
    (ge_of_tendsto hUlim (.of_forall fun n ↦ Profile.mass_le_mass (Profile.countInf_le U n)))
  have hyz : y ≤ z :=
    Profile.countSup_le fun n ↦ Profile.le_countInf fun m ↦
      le_of_ae (hL n) (hU m) ((hL' n).trans (hU' m))
  have hae : y.toFun =ᵐ[kappa G] z.toFun := by
    rw [← Profile.dist_eq_zero_iff, Profile.dist_of_le hyz, hmy, hmz, sub_self]
  have hl : LowerSemicontinuous y :=
    lowerSemicontinuous_ciSup (Profile.bddAbove_apply hb) (fun n ↦ (hL n).lowerSemicontinuous)
  have hu : UpperSemicontinuous z :=
    upperSemicontinuous_ciInf (Profile.bddBelow_apply U) (fun n ↦ (hU n).upperSemicontinuous)
  refine ⟨y, Profile.countSup_le hLB, ?_, ?_, ?_⟩
  · intro i j hij t
    exact iSup_congr fun n ↦ hR n i j hij t
  · refine hae.mono fun p hp ↦ tendsto_order.2 ⟨?_, ?_⟩
    · exact fun _ h ↦ hl p _ h
    · intro a ha
      exact (hu p a (hp.symm.trans_lt ha)).mono fun q h ↦ (hyz q).trans_lt h
  · rw [Profile.dist_of_le_ae hy, hmy, sub_self]

variable [T2Space G]

theorem exists_left_bump {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 1) :
    ∃ b : Profile G, b.mass = 1 ∧ support b ⊆ U ∩ {z | z.1.toAdd ≤ 0} := by
  have ht : Tendsto (fun t ↦ (Multiplicative.ofAdd t, (1 : G))) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact (by fun_prop : Continuous (fun t : ℝ ↦ (Multiplicative.ofAdd t, (1 : G)))).tendsto 0
  have hh := ht.eventually (eventually_mem_set.mpr (interior_mem_nhds.mpr hU))
  obtain ⟨t, ht1, ht2⟩ := (hh.and eventually_mem_nhdsWithin).exists
  obtain ⟨K, hK, hk, hku⟩ := exists_compact_subset (isOpen_interior.inter
    (isOpen_lt (f := fun z : TimeGroup G ↦ z.1.toAdd) (g := fun _ ↦ (0 : ℝ))
      (by fun_prop) continuous_const)) (show (_, _) ∈ _ from ⟨ht1, ht2⟩)
  have hm : 0 < (kappa G).real K :=
    ENNReal.toReal_pos ((kappa G).measure_pos_of_mem_nhds (mem_interior_iff_mem_nhds.mp hk)).ne'
      hK.measure_lt_top.ne
  refine ⟨Profile.strip hK.measurableSet (by simpa only [hK.isClosed.closure_eq])
    ⟨_, inv_nonneg.mpr hm.le⟩, ?_, ?_⟩
  · erw [Profile.mass_strip]; exact mul_inv_cancel₀ hm.ne'
  · erw [Profile.coe_strip]
    exact support_indicator_subset.trans (fun z hz ↦
      ⟨interior_subset (hku hz).1, (show z.1.toAdd < 0 from (hku hz).2).le⟩)

variable [SecondCountableTopology G]

omit [T2Space G] in
private theorem convol_bounds {b : Profile G} (hb : b.mass = 1)
    (h : ∀ z ∈ support b, (x.left z).toFun ≤ᵐ[kappa G] y.toFun) :
    (b.convolve x).toFun ≤ᵐ[kappa G] y.toFun ∧
    x.toFun ≤ᵐ[kappa G] (b.check.convolve y).toFun := by
  constructor
  · have h' : ∀ᵐ t ∂kappa G, ∀ᵐ z ∂kappa G,
        b z * x (z⁻¹ * t) ≤ b z * y t := by
      rw [Measure.ae_ae_comm]
      · refine .of_forall fun z ↦ ?_
        by_cases hz : b z = 0
        · simp [hz]
        exact (h z hz).mono fun _ ht ↦ mul_le_mul_of_nonneg_left ht (b.nonneg z)
      · exact measurableSet_le
          ((b.measurable.comp measurable_snd).mul
            (x.measurable.comp (measurable_snd.inv.mul measurable_fst)))
          ((b.measurable.comp measurable_snd).mul (y.measurable.comp measurable_fst))
    refine h'.mono fun t ht ↦ ?_
    calc
      _ ≤ ∫ z, b z * y t ∂kappa G := integral_mono_ae
        (b.isSignal.integrable_mulConv x.isSignal t) (b.integrable.mul_const _) ht
      _ = y t := by rw [integral_mul_const, ← Profile.mass, hb, one_mul]
  · have h' : ∀ᵐ t ∂kappa G, ∀ᵐ z ∂kappa G,
        b.check z * x t ≤ b.check z * y (z⁻¹ * t) := by
      rw [Measure.ae_ae_comm]
      · refine .of_forall fun z ↦ ?_
        by_cases hz : b z⁻¹ = 0
        · simp [hz]
        refine ((measurePreserving_mul_left _ z⁻¹).quasiMeasurePreserving.ae
          (h z⁻¹ hz)).mono fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (b.check.nonneg z)
        simpa using ht
      · exact measurableSet_le
          ((b.check.measurable.comp measurable_snd).mul (x.measurable.comp measurable_fst))
          ((b.check.measurable.comp measurable_snd).mul
            (y.measurable.comp (measurable_snd.inv.mul measurable_fst)))
    refine h'.mono fun t ht ↦ ?_
    calc
      _ = ∫ z, b.check z * x t ∂kappa G := by
        rw [integral_mul_const, ← Profile.mass, Profile.mass_check, hb, one_mul]
      _ ≤ _ := integral_mono_ae (b.check.integrable.mul_const _)
        (b.check.isSignal.integrable_mulConv y.isSignal t) ht

private theorem pair_envelopes (hc : Tendsto c (𝓝 1) (𝓝 1))
    (hR : LocalLabels R) (hx : LabelRespect R x)
    (h : ∀ᶠ z in 𝓝 1, z.1.toAdd ≤ 0 → (c z • x.left z).toFun ≤ᵐ[kappa G] y.toFun)
    (a : ℝ) (ha : a ∈ Ioo 0 1) :
    (∃ L : Profile G, L.mass = a * x.mass ∧ Continuous L ∧ L.toFun ≤ᵐ[kappa G] y.toFun ∧
      LabelRespect R L) ∧
    (∃ U : Profile G, U.mass = a⁻¹ * y.mass ∧ Continuous U ∧ x.toFun ≤ᵐ[kappa G] U.toFun) := by
  let d : ℝ≥0 := ⟨a, ha.1.le⟩
  have hd : d < 1 := ha.2
  obtain ⟨b, hb, hs⟩ := exists_left_bump ((h.and hR.left).and (hc.eventually (lt_mem_nhds hd)))
  have hab (z) (hz : z ∈ support b) : ((d • x).left z).toFun ≤ᵐ[kappa G] y.toFun :=
    ((hs hz).1.1.1 (hs hz).2).mono fun _ ht ↦
      le_trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hs hz).1.2.le) (x.nonneg _)) ht
  obtain ⟨hl, hu⟩ := convol_bounds hb hab
  constructor
  · refine ⟨_, by simp [hb, show (d : ℝ) = a from rfl], b.continuous_convolve _, hl, ?_⟩
    intro i j hij t
    rw [Profile.convolve_apply, Profile.convolve_apply]
    congr 1
    ext z
    by_cases hz : b z = 0
    · simp only [hz, zero_mul]
    · exact congrArg (b z * ·) ((hs hz).1.1.2 _ (hx.smul d) i j hij t)
  · refine ⟨d⁻¹ • (b.check.convolve y), by simp [hb, show (d : ℝ) = a from rfl],
      continuous_const.mul (b.check.continuous_convolve y), hu.mono fun t ht ↦ ?_⟩
    rw [Profile.smul_apply, NNReal.coe_inv]
    exact (le_inv_mul_iff₀ ha.1).mpr ht

theorem sandwich (hc : Tendsto c (𝓝 1) (𝓝 1))
    (hR : LocalLabels R) {δ : ℝ} (hδ : 0 < δ) {B : Profile G}
    (hB : Continuous B) (X : ℝ → Profile G) (hb : ∀ t ∈ Ioo 0 δ, X t ≤ B)
    (hx : ∀ t ∈ Ioo 0 δ, LabelRespect R (X t))
    (h : ∀ s ∈ Ioo 0 δ, ∀ t ∈ Ioo 0 δ, s < t →
      ∀ᶠ z in 𝓝 1, z.1.toAdd ≤ 0 → (c z • (X t).left z).toFun ≤ᵐ[kappa G] (X s).toFun) :
    ∃ t ∈ Ioo 0 δ, ∃ y ≤ B, LabelRespect R y ∧ y.Jordan ∧ dist y (X t) = 0 := by
  have hc1 : c 1 = 1 :=
    tendsto_nhds_unique (tendsto_pure_nhds c 1) (hc.mono_left (pure_le_nhds _))
  let m t := (X t).mass
  have hm : AntitoneOn m (Ioo 0 δ) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl|hst
    · exact le_rfl
    apply Profile.mass_le_mass_ae
    simpa [hc1] using (h s hs t ht hst).self_of_nhds (by simp)
  obtain ⟨t, ht, hmt⟩ : ∃ t ∈ Ioo 0 δ, ContinuousWithinAt m (Ioo 0 δ) t := by
    by_contra! hh
    have hn := hm.countable_not_continuousWithinAt.measure_zero volume
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hδ)).ne'
      (measure_mono_null (by exact fun t ht ↦ ⟨ht, hh t ht⟩) hn)
  have htend := hmt.continuousAt (isOpen_Ioo.mem_nhds ht)
  obtain ⟨a, -, ha, ha'⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨s, -, hs, hs'⟩ := exists_seq_strictMono_tendsto' ht.1
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_strictAnti_tendsto' ht.2
  have hsi (n) : s n ∈ Ioo 0 δ := ⟨(hs n).1, (hs n).2.trans ht.2⟩
  have hui (n) : u n ∈ Ioo 0 δ := ⟨ht.1.trans (hu n).1, (hu n).2⟩
  choose L hLm hLc hLa hLR using fun n ↦
    (pair_envelopes hc hR (hx _ (hui n)) (h _ ht _ (hui n) (hu n).1) _ (ha n)).1
  choose U hUm hUc hUa using fun n ↦
    (pair_envelopes hc hR (hx _ ht) (h _ (hsi n) _ ht (hs n).2) _ (ha n)).2
  refine ⟨t, ht, of_envelopes hB (hb t ht) L U hLc hUc hLa hUa hLR ?_ ?_⟩
  · simp_rw [hLm]
    simpa using ha'.mul (htend.tendsto.comp hu')
  · simp_rw [hUm]
    simpa using (ha'.inv₀ one_ne_zero).mul (htend.tendsto.comp hs')

end Recovery
end OAI.NumberTheory.Langlands.ArithmeticIntersections
