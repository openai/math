module

public import OAI.NumberTheory.Langlands.TestCompare

/-!
# Comparing ideal laws across measures

Use pairs of strict approximants in the sum measure. Mutual
strict comparison gives equality for positive functions in
both L¹'s; thus equal integrals, thus equal measures.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Profile _root_.MeasureTheory Filter Set
open scoped ENNReal Topology

variable {R : Arith}

namespace IdealLaw

section push

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [One Y] {μ : Measure X} {ν : Measure Y}
  {I : (X → ℝ) → R.Ideal} {f : X → Y}

def roll (I : (X → ℝ) → R.Ideal) (f : X → Y) (b : Y → ℝ) : R.Ideal :=
  I ((({1}ᶜ : Set Y).indicator b) ∘ f)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem roll_eq {b : Y → ℝ} (h : b 1 = 0) : roll I f b = I (b ∘ f) := by
  unfold roll
  rw [indicator_eq_self.mpr (subset_compl_singleton_iff.mpr (by simpa using h))]

theorem push [MeasurableSingletonClass Y] (l : IdealLaw μ I) (hf : Measurable f) :
    IdealLaw (mapOffOne f μ) (roll I f) := by
  rw [mapOffOne_eq_restrict_map hf.aemeasurable]
  let s : Set Y := {1}ᶜ
  have hs : MeasurableSet s := (measurableSet_singleton _).compl
  have hi {b} (hb : InCone ((μ.map f).restrict s) b) :
      Integrable (s.indicator b) (μ.map f) :=
    (integrable_indicator_iff hs).2 hb.integrable
  have hc {b} (hb : InCone ((μ.map f).restrict s) b) :
      InCone μ (s.indicator b ∘ f) :=
    ⟨fun _ => indicator_nonneg (fun x _ => hb.nonneg x) _,(hi hb).comp_measurable hf⟩
  constructor
  · intro a b ha hb
    have e : s.indicator (a+b) = s.indicator a + s.indicator b := indicator_add ..
    unfold roll
    rw [e]
    exact l.add (hc ha) (hc hb)
  · intro b hb
    exact (l.mass (hc hb)).trans
      ((integral_map hf.aemeasurable (hi hb).aestronglyMeasurable).symm.trans
      (integral_indicator hs))

end push

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {μ ν : Measure (TimeGroup G)}
  {I J : (TimeGroup G → ℝ) → R.Ideal}

private theorem limit (l : IdealLaw μ I) (le : μ ≤ ν) (hn : FiniteOffOne ν)
    {b} (hb : InCone ν b)
    (a : ℕ → Profile G) (ha : ∀ n, (a n).ContactTest)
    (t : Tendsto (fun n => ∫ z, ‖a n z - b z‖ ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => I (a n)) atTop (𝓝 (I b)) := by
  have mono {f} (hf : InCone ν f) : InCone μ f :=
    ⟨hf.nonneg,hf.integrable.mono_measure le⟩
  have c n := (ha n).asCone.cone hn
  refine l.tendsto (.of_forall fun n => mono (c n)) (mono hb)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun n => ?_)
  exact integral_mono_measure le (.of_forall fun _ => norm_nonneg _)
    ((c n).integrable.sub hb.integrable).norm

theorem equal (l : IdealLaw μ I) (k : IdealLaw ν J)
    (hm : FiniteOffOne μ) (hn : FiniteOffOne ν)
    (h : ∀ a d : Profile G, a.ContactTest → d.ContactTest →
      d.Covers a.shadow → I d ≤ J a ∧ J d ≤ I a) :
    μ = ν ∧ ∀ b, InCone ν b → I b = J b := by
  have hs : FiniteOffOne (μ + ν) :=
    ⟨by rw [Measure.add_apply, hm.zero, hn.zero, add_zero],
     fun hc hoff => by
       rw [Measure.add_apply]
       exact ENNReal.add_lt_top.mpr ⟨hm.lt_top hc hoff,hn.lt_top hc hoff⟩⟩
  have hm' : μ ≤ μ + ν := by intro s; rw [Measure.add_apply]; exact le_self_add
  have hn' : ν ≤ μ + ν := by intro s; rw [Measure.add_apply]; exact le_add_self
  have eq b (hb : InCone (μ+ν) b) : I b = J b := by
    obtain ⟨a,d,ha,hd,cov,ta,td⟩ := hs.paired hb
    have e n := h _ _ (ha n) (hd n) (cov n)
    exact le_antisymm
      (le_of_tendsto_of_tendsto' (l.limit hm' hs hb d hd td) (k.limit hn' hs hb a ha ta)
        fun n => (e n).1)
      (le_of_tendsto_of_tendsto' (k.limit hn' hs hb d hd td) (l.limit hm' hs hb a ha ta)
        fun n => (e n).2)
  suffices μ = ν by
    subst μ
    exact ⟨rfl,fun b hb => eq b ⟨hb.nonneg,hb.integrable.add_measure hb.integrable⟩⟩
  have := hs.sigmaFinite
  suffices μ.restrict (⋃ i, spanningSets (μ+ν) i) = ν.restrict (⋃ i, spanningSets (μ+ν) i) by
    simpa using this
  refine Measure.restrict_iUnion_congr.mpr fun i => ?_
  ext t ht
  rw [Measure.restrict_apply ht,Measure.restrict_apply ht]
  let s := t ∩ spanningSets (μ+ν) i
  have ms : MeasurableSet s := ht.inter (measurableSet_spanningSets ..)
  have fs : (μ+ν) s < ∞ := (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ..)
  have hb : InCone (μ+ν) (s.indicator 1) :=
    ⟨indicator_nonneg (fun _ _ => zero_le_one),
     (integrable_indicator_iff ms).mpr (integrableOn_const fs.ne)⟩
  have e : μ.real s = ν.real s := by
    rw [← integral_indicator_one ms, ← integral_indicator_one ms,
      ← l.mass ⟨hb.nonneg,hb.integrable.mono_measure hm'⟩,
      ← k.mass ⟨hb.nonneg,hb.integrable.mono_measure hn'⟩, eq _ hb]
  exact (ENNReal.toReal_eq_toReal_iff' ((hm' s).trans_lt fs).ne ((hn' s).trans_lt fs).ne).mp e

end IdealLaw
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
