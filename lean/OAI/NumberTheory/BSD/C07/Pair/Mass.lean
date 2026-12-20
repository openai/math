module

public import OAI.NumberTheory.BSD.C07.Pair.Fiber
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Box measure by frequency disintegration

In a single frequency, age-prefix intersection lengths give an ordinary
Stieltjes measure. Applying this in the frequency fibers of a bandwidth-stable
cut, we obtain a kernel (up to null modification) by the differentiation theorem.
Integrating this kernel constructs the two-coordinate measure.

* `C07.Age.measure`: age-prefix measure in a lattice with ages
* `BoxLaw.mass`: the defining property of `boxMass`
* `BoxLaw.boxMass_mono`
* `BoxLaw.integral_boxMass`: disintegration over log-frequency
-/

public section
noncomputable section

open Set MeasureTheory Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L]

namespace C07.Age

variable (a : Age L)

private theorem len_inf_cont (x : L) : Continuous (fun u => len (a.boxlet u ⊓ x)) :=
  continuous_len.comp (a.continuous_boxlet.inf continuous_const)

private def st (x : L) : StieltjesFunction ℝ where
  toFun u := len (a.boxlet u ⊓ x)
  mono' := fun _ _ h => len_mono (inf_le_inf_right _ (a.mono h))
  right_continuous' _ := (a.len_inf_cont x).continuousWithinAt

/-- Age distribution of a cut. -/
def measure (x : L) : Measure ℝ := (a.st x).measure

private theorem st_apply (x : L) (u : ℝ) : a.st x u = len (a.boxlet u ⊓ x) := rfl

private theorem tendsto_bot (x : L) : Tendsto (a.st x) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot 0] with u hu
  rw [st_apply, a.boxlet_of_nonpos hu, bot_inf_eq, len_bot]

theorem measure_Iic (x : L) (u : ℝ) :
    a.measure x (Iic u) = ENNReal.ofReal (len (a.boxlet u ⊓ x)) := by
  rw [measure, StieltjesFunction.measure_Iic _ (a.tendsto_bot x), sub_zero, st_apply]

theorem measure_univ (x : L) : a.measure x univ = ENNReal.ofReal (len x) := by
  rw [measure, StieltjesFunction.measure_univ _ (u := len x) (a.tendsto_bot x), sub_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop a.height] with u hu
  rw [st_apply, a.boxlet_of_height_le hu, top_inf_eq]

instance (x : L) : IsFiniteMeasure (a.measure x) :=
  ⟨by rw [measure_univ]; exact ENNReal.ofReal_lt_top⟩

theorem measure_Ioc (x : L) (u : ℝ) :
    a.measure x (Ioc 0 u) = ENNReal.ofReal (len (a.boxlet u ⊓ x)) := by
  rw [measure, StieltjesFunction.measure_Ioc, st_apply, st_apply, boxlet_zero, bot_inf_eq, len_bot,
    sub_zero]

theorem measure_real_Ioc (x : L) (u : ℝ) :
    (a.measure x).real (Ioc 0 u) = len (a.boxlet u ⊓ x) := by
  rw [Measure.real, measure_Ioc, ENNReal.toReal_ofReal (len_nonneg _)]

theorem ae_measure (x : L) : ∀ᵐ u ∂a.measure x, u ∈ Ioc 0 a.height := by
  rw [ae_iff]
  change a.measure x (Ioc 0 a.height)ᶜ = 0
  rw [measure_compl measurableSet_Ioc (measure_ne_top _ _), measure_univ, measure_Ioc,
    boxlet_height, top_inf_eq, tsub_self]

theorem measure_mono : Monotone a.measure := by
  intro x y hxy
  -- difference is monotone
  have hd (u) : len (a.boxlet u ⊓ y) - len (a.boxlet u ⊓ x) = gap (a.boxlet u ⊓ y) x := by
    rw [gap_eq, inf_assoc, inf_eq_right.mpr hxy]
  let d : StieltjesFunction ℝ :=
    { toFun u := len (a.boxlet u ⊓ y) - len (a.boxlet u ⊓ x)
      mono' := by
        intro u v h
        dsimp only
        rw [hd, hd]
        exact gap_mono_left (inf_le_inf_right _ (a.mono h)) _
      right_continuous' _ :=
        ((a.len_inf_cont y).sub (a.len_inf_cont x)).continuousWithinAt }
  have he : a.st y = d + a.st x := by
    ext u
    exact (sub_add_cancel _ _).symm
  rw [measure, measure, he, StieltjesFunction.measure_add]
  intro s; rw [Measure.add_apply]; exact le_add_self

end C07.Age

namespace BoxLaw

variable {B b : Box} {slot : Box → L} (hs : BoxLaw B slot)
variable {x y : L}

open ProbabilityTheory

/-- A measurable kernel agreeing almost everywhere. -/
private theorem exists_kernel (hx : BandStable B slot x) :
    ∃ κ : Kernel ℝ ℝ, IsFiniteKernel κ ∧
      ∀ᵐ t ∂volume.restrict B.band.Ioc, κ t = (hs.fage t).measure (hs.eval t x) := by
  classical
  let m := volume.restrict B.band.Ioc
  let μ t := (hs.fage t).measure (hs.eval t x)
  have hq (q : ℚ) : AEMeasurable (fun t => μ t (Iic (q : ℝ))) m := by
    simp only [μ, C07.Age.measure_Iic, ← hs.eval_ageCut, ← hs.eval_inf]
    exact (hs.integrable_len_eval ((hs.bandStable_ageCut _).inf hs hx)).aemeasurable.ennreal_ofReal
  choose g hg hg' using hq
  have hall : ∀ᵐ t ∂m, ∀ q, μ t (Iic (q : ℚ)) = g q t := ae_all_iff.mpr hg'
  obtain ⟨s, hsub, hmeas, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  let ν t := if t ∈ s then 0 else μ t
  have hf (t) : IsFiniteMeasure (ν t) := by dsimp [ν]; split <;> infer_instance
  have hν (q : ℚ) : Measurable fun t => ν t (Iic (q : ℝ)) := by
    suffices (fun t => ν t (Iic (q : ℝ))) = fun t => if t ∈ s then 0 else g q t by
      rw [this]
      exact Measurable.ite hmeas measurable_const (hg q)
    funext t
    dsimp [ν]
    split
    · simp
    · rename_i ht
      exact not_not.mp (mt (@hsub t) ht) q
  have hνm : Measurable ν := by
    apply Measurable.measure_of_isPiSystem Real.borel_eq_generateFrom_Iic_rat
    · intro a ha b hb _
      obtain ⟨p, hp⟩ := mem_iUnion.mp ha
      obtain ⟨q, hq⟩ := mem_iUnion.mp hb
      rw [mem_singleton_iff.mp hp, mem_singleton_iff.mp hq, Iic_inter_Iic]
      exact mem_iUnion.mpr ⟨min p q, by rw [Rat.cast_min]; exact rfl⟩
    · intro a ha
      obtain ⟨q, hq⟩ := mem_iUnion.mp ha
      rw [mem_singleton_iff.mp hq]
      exact hν q
    · obtain ⟨q, hq⟩ := exists_rat_gt B.h
      convert hν q using 1
      ext t
      dsimp [ν, μ]
      split
      · simp
      · rw [C07.Age.measure_Iic, C07.Age.measure_univ, (hs.fage t).boxlet_of_height_le hq.le,
          top_inf_eq]
  refine ⟨⟨ν, hνm⟩, ⟨ENNReal.ofReal (total L / B.band.ell), ENNReal.ofReal_lt_top, ?_⟩, ?_⟩
  · intro t
    change ν t univ ≤ _
    dsimp [ν, μ]
    split
    · simp
    · rw [C07.Age.measure_univ, ← hs.total_fiber t]
      exact ENNReal.ofReal_le_ofReal (len_le_total _)
  · exact (show ∀ᵐ t ∂m, t ∉ s by rw [ae_iff]; simpa).mono fun t ht => ite_eq_right ht

private theorem mass_of_kernel (hx : BandStable B slot x) (κ : Kernel ℝ ℝ) [IsFiniteKernel κ]
    (hκ : ∀ᵐ t ∂volume.restrict B.band.Ioc, κ t = (hs.fage t).measure (hs.eval t x)) :
    IsBoxMass B slot x ((volume.restrict B.band.Ioc) ⊗ₘ κ) := by
  have hm : MeasurableSet B.band.Ioc := measurableSet_Ioc
  have hf : IsFiniteMeasure (volume.restrict B.band.Ioc) := by unfold Band.Ioc; infer_instance
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.ae_compProd_iff]
    · filter_upwards [ae_restrict_mem hm, hκ] with t ht h
      rw [h]
      exact ((hs.fage t).ae_measure _).mono fun _ h => ⟨ht, h⟩
    · exact B.measurableSet_Ioc_box
  intro b hb
  rw [Measure.real, Measure.compProd_apply (Box.measurableSet_Ioc_box _)]
  suffices ∫⁻ t in B.band.Ioc, κ t (Prod.mk t ⁻¹' b.Ioc) =
      ENNReal.ofReal (len (x ⊓ slot b)) by
    rw [this, ENNReal.toReal_ofReal (len_nonneg _)]
  have hxb := hx.inf hs (hs.bandStable_slot hb)
  rw [← hs.integral_len_eval hxb, ofReal_integral_eq_lintegral_ofReal
    (hs.integrable_len_eval hxb) (.of_forall fun _ => len_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hm, hκ] with t ht h
  rw [h, hs.eval_inf]
  by_cases htb : t ∈ b.band.Ioc
  · have he : Prod.mk t ⁻¹' b.Ioc = Ioc 0 b.h := by ext; simp [Box.Ioc, htb]
    rw [he, C07.Age.measure_Ioc, hs.eval_slot_of_mem hb htb, inf_comm]
  · have he : Prod.mk t ⁻¹' b.Ioc = ∅ := by ext; simp [Box.Ioc, htb]
    rw [he, measure_empty, hs.eval_slot_of_notMem ht hb htb, inf_bot_eq, len_bot,
      ENNReal.ofReal_zero]

include hs

theorem mass (hx : BandStable B slot x) :
    IsBoxMass B slot x (boxMass B slot x) := by
  obtain ⟨κ, _, hκ⟩ := hs.exists_kernel hx
  have h := hs.mass_of_kernel hx κ hκ
  rwa [h.boxMass_eq]

theorem boxMass_apply (hx : BandStable B slot x) {s : Set (ℝ × ℝ)} (h : MeasurableSet s) :
    boxMass B slot x s =
      ∫⁻ t in B.band.Ioc, (hs.fage t).measure (hs.eval t x) (Prod.mk t ⁻¹' s) := by
  obtain ⟨κ, _, hκ⟩ := hs.exists_kernel hx
  rw [(hs.mass_of_kernel hx κ hκ).boxMass_eq, Measure.compProd_apply h]
  exact lintegral_congr_ae (hκ.mono fun t ht => by simp only [ht])

theorem integral_boxMass (hx : BandStable B slot x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    (hf : Integrable f (boxMass B slot x)) :
    ∫ z, f z ∂(boxMass B slot x) =
      ∫ t in B.band.Ioc, ∫ u, f (t, u) ∂((hs.fage t).measure (hs.eval t x)) := by
  obtain ⟨κ, _, hκ⟩ := hs.exists_kernel hx
  rw [(hs.mass_of_kernel hx κ hκ).boxMass_eq] at hf ⊢
  rw [Measure.integral_compProd hf]
  exact integral_congr_ae (hκ.mono fun t ht => by simp only [ht])

theorem boxMass_mono (hx : BandStable B slot x) (hy : BandStable B slot y) (hxy : x ≤ y) :
    boxMass B slot x ≤ boxMass B slot y := by
  refine Measure.le_iff.mpr fun s h => ?_
  rw [hs.boxMass_apply hx h, hs.boxMass_apply hy h]
  exact lintegral_mono fun t => (hs.fage t).measure_mono (hs.eval_mono t hxy) _

theorem boxMass_le (hx : BandStable B slot x) :
    boxMass B slot x ≤ ENNReal.ofReal (total L / B.m) • B.vol := by
  rw [← hs.boxMass_top]
  exact hs.boxMass_mono hx hs.bandStable_top le_top

theorem boxMass_real_univ (hx : BandStable B slot x) :
    (boxMass B slot x).real univ = len x :=
  (hs.mass hx).real_univ hs

theorem boxMass_real_Ioc (hx : BandStable B slot x) (hb : b ≤ B) :
    (boxMass B slot x).real b.Ioc = len (x ⊓ slot b) :=
  (hs.mass hx).law hb

theorem boxMass_inf_slot (hx : BandStable B slot x) (hb : b ≤ B) :
    boxMass B slot (x ⊓ slot b) = (boxMass B slot x).restrict b.Ioc :=
  ((hs.mass hx).inf_slot hs hb).boxMass_eq

theorem boxMass_slot (hb : b ≤ B) :
    boxMass B slot (slot b) = ENNReal.ofReal (total L / B.m) • b.vol := by
  rw [← top_inf_eq (slot b), hs.boxMass_inf_slot hs.bandStable_top hb, hs.boxMass_top,
    Measure.restrict_smul, Box.vol_restrict hb]

end BoxLaw
end OAI.NumberTheory.BSD
