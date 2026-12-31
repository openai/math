module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI

/-!
# Unfolding at one leg
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Surface

open Analysis.Langlands

open TimeGroup _root_.MeasureTheory Set Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (B : Surface G) {p : Nat.Primes}

variable (G p) in
/-- Fundamental strip. -/
def window (a : ℝ) : Set (TimeGroup G) := {y | y.1.toAdd ∈ Ioc a (a+logPrime p)}

variable (a : ℝ)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma measurableSet_window : MeasurableSet (window G p a) :=
  (preserving_toAdd.measurable.comp measurable_fst) measurableSet_Ioc

local notation "W" => window G p a
local notation "leg" => phaseLeg (p := p) (B.phi p)

variable (z : PhasePair G p)

lemma unique_leg : ∃! n : ℤ, leg n z ∈ W := by
  simp_rw [window, mem_ofPred, phaseLeg_time, add_sub_right_comm]
  simpa only [zsmul_eq_mul] using
    existsUnique_add_zsmul_mem_Ioc (logPrime_pos p) (z.1.val.1.toAdd - z.2.val.1.toAdd) a

def focalIndex : ℤ := (B.unique_leg a z).exists.choose

def focal : TimeGroup G := leg (B.focalIndex a z) z

lemma focal_mem : B.focal a z ∈ W := (B.unique_leg a z).exists.choose_spec

lemma leg_mem_iff (n) : leg n z ∈ W ↔ n = B.focalIndex a z :=
  ⟨fun h => (B.unique_leg a z).unique h (B.focal_mem a z),
   fun e => e.symm ▸ B.focal_mem a z⟩

lemma rayPull_focal (s h v) {f} (hf : ∀ n, leg n z ∉ W → f (leg n z) = 0) :
    B.rayPull z s h v f =
      h z.1 + s * v z.2 + rayFactor s (B.focal a z) * f (B.focal a z) := by
  unfold rayPull
  congr 1
  change _ = rayFactor s (leg (B.focalIndex a z) z) * f (leg (B.focalIndex a z) z)
  apply finsum_eq_single
  intro n hn
  rw [hf n (mt (B.leg_mem_iff a z n).mp hn), mul_zero]

lemma foot_focal (s) {f : Age G} (hf : f.InPitch (Ioc a (a+logPrime p))) :
    B.foot z s (B.rel f) = rayFactor s (B.focal a z) * f (B.focal a z) := by
  rw [foot, B.age_rel, B.rayPull_focal a z s _ _ (fun _ => hf _)]
  simp

variable [SecondCountableTopology G]

lemma measurable_focal : Measurable (B.focal (p := p) a) := by
  intro s hs
  have : (B.focal a) ⁻¹' s = ⋃ n, (leg n) ⁻¹' (W ∩ s) := by
    ext z
    simp [B.leg_mem_iff a z, focal]
  rw [this]
  exact .iUnion fun n => (continuous_phaseLeg ..).measurable
    ((measurableSet_window a).inter hs)

lemma embedding_focal [T2Space G] :
    MeasurableEmbedding (fun z : PhasePair G p => (B.focal a z,z.2)) := by
  let := TopologicalSpace.metrizableSpaceMetric G
  let := (measurableSet_phaseSet G p).standardBorel
  apply ((B.measurable_focal a).prodMk measurable_snd).measurableEmbedding
  intro z z' e
  change phaseRun p (B.phi p) true (B.focalIndex a z,z) =
    phaseRun p (B.phi p) true (B.focalIndex a z',z') at e
  exact congrArg Prod.snd ((phaseRun_bijective ..).injective e)

lemma preserving_focal :
    MeasurePreserving (fun z => (B.focal a z,z.2)) (legMeasure G p)
      (((kappa G).restrict W).prod (phaseMeasure G p)) := by
  have hm := (B.measurable_focal (p := p) a).prodMk measurable_snd
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hs]
  have ht := hs.inter ((measurableSet_window (p := p) a).prod MeasurableSet.univ)
  rw [← lintegral_indicator_one (hm hs), ← lintegral_indicator_one ht,
      ← lintegral_phaseRun p (B.phi p) (i := true)]
  swap
  · exact aemeasurable_const.indicator ht
  refine lintegral_congr fun z => ?_
  rw [tsum_eq_single (B.focalIndex a z)]
  · rw [show phaseRun p (B.phi p) true (B.focalIndex a z,z) = (B.focal a z,z.2) from rfl]
    by_cases h : (B.focal a z,z.2) ∈ s
    · rw [indicator_of_mem (show z ∈ _ from h), indicator_of_mem]
      · rfl
      · exact ⟨h,B.focal_mem a z,trivial⟩
    · rw [indicator_of_notMem (show z ∉ _ from h), indicator_of_notMem]
      exact fun e => h e.1
  · intro n hn
    simp [phaseRun, indicator, B.leg_mem_iff, hn]

lemma map_focal :
    (legMeasure G p).map (B.focal a) =
      ENNReal.ofReal (logPrime p) • (kappa G).restrict W := by
  have h := B.preserving_focal (p := p) a
  rw [← phaseMeasure_univ G p, ← Measure.map_fst_prod, ← h.map_eq,
    Measure.map_map measurable_fst h.measurable]
  rfl

lemma quasi_focal :
    Measure.QuasiMeasurePreserving (B.focal a) (legMeasure G p) (kappa G) := by
  refine ⟨B.measurable_focal a,fun s hs => ?_⟩
  rw [B.map_focal, Measure.smul_apply, Measure.restrict_apply' (measurableSet_window a),
    measure_mono_null inter_subset_left hs, smul_zero]

variable {f : TimeGroup G → ℝ}

lemma integrable_focal (hf : Integrable f (kappa G)) :
    Integrable (fun z => f (B.focal a z)) (legMeasure G p) := by
  apply Integrable.comp_measurable _ (B.measurable_focal a)
  rw [B.map_focal]
  exact hf.restrict.smul_measure ENNReal.ofReal_ne_top

lemma integral_focal (hf : Integrable f (kappa G)) :
    (∫ z, f (B.focal a z) ∂legMeasure G p) =
      logPrime p * ∫ y in W, f y ∂kappa G := by
  rw [← integral_map (B.measurable_focal a).aemeasurable, B.map_focal,
      integral_smul_measure, ENNReal.toReal_ofReal (logPrime_pos p).le, smul_eq_mul]
  rw [B.map_focal]
  exact (hf.restrict.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable

end OAI.NumberTheory.Langlands.BlochKato.Surface
