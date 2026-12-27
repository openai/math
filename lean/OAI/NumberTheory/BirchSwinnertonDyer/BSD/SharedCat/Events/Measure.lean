module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Length measure of events

For a countably additive event system on an object in a length category, the finite measure
given on measurable sets by rank of the event. Consequences of countable additivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology _root_.CategoryTheory CategoryTheory Limits MeasureTheory

namespace BSD.SharedCat.Events

open scoped RankMetric symmDiff ENNReal
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] {V W : C}
  {X Y : Type*} {m : MeasurableSpace X} [MeasurableSpace Y]
  (E : Events X (End V)) {s t : Set X}


theorem size_obj_union (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    size (E.obj (s ∪ t)) = size (E.obj s) + size (E.obj t) := by
  rw [E.obj_union hs ht, ← size_inf_add_size_sup, (E.disjoint_obj hd).eq_bot, size_bot,
    zero_add]

theorem dirDist_obj (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dirDist (E.obj s) (E.obj t) = size (E.obj (s \ t)) := by
  rw [dirDist, ← E.obj_inter hs ht, sub_eq_iff_eq_add, ← E.size_obj_union (hs.diff ht)
    (hs.inter ht) (Set.disjoint_sdiff_left.mono_right inter_subset_right), sdiff_union_inter]

theorem norm_eq_size (s) : ‖E s‖ = size (E.obj s) := rfl

theorem dist_eq_size (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (E s) (E t) = size (E.obj (s ∆ t)) := by
  rw [← E.image_sub hs ht]
  rfl


theorem dist_obj (s t) : dist (E.obj s) (E.obj t) = dist (E s) (E t) := by
  by_cases hs : MeasurableSet s; swap
  · rw [E.obj_not_measurable hs, E.not_measurable hs, dist_bot_eq_size',
      dist_zero_left, E.norm_eq_size]
  by_cases ht : MeasurableSet t; swap
  · rw [E.obj_not_measurable ht, E.not_measurable ht, dist_bot_eq_size,
      dist_zero_right, E.norm_eq_size]
  rw [dist_eq_dirDist_add, E.dirDist_obj hs ht, E.dirDist_obj ht hs, E.dist_eq_size hs ht,
    Set.symmDiff_def, E.size_obj_union (hs.diff ht) (ht.diff hs)
      (Set.disjoint_sdiff_left.mono_right Set.sdiff_subset)]

theorem tendsto_iff_tendsto_obj {ι : Type*} {s : ι → Set X} {l : Filter ι} {t : Set X} :
    Tendsto (fun i => E (s i)) l (𝓝 (E t)) ↔
      Tendsto (fun i => E.obj (s i)) l (𝓝 (E.obj t)) := by
  conv_lhs => rw [tendsto_iff_dist_tendsto_zero]
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_obj]


theorem isCountablyAdditive_iff_size :
    E.IsCountablyAdditive ↔ ∀ s : ℕ → Set X, (∀ i, MeasurableSet (s i)) → Monotone s →
      Tendsto (fun i => size (E.obj (s i))) atTop (𝓝 (size (E.obj (⋃ i, s i)))) := by
  constructor
  · exact fun h _ hs hm =>
      (continuous_size.tendsto _).comp (E.tendsto_iff_tendsto_obj.mp (h hs hm))
  · intro h s hs hm
    rw [E.tendsto_iff_tendsto_obj, tendsto_iff_dist_tendsto_zero]
    have hh := (h s hs hm).const_sub (size (E.obj (⋃ i, s i)))
    rw [sub_self] at hh
    refine hh.congr fun i => ?_
    rw [dist_comm, dist_eq_size_sub (E.obj_mono (subset_iUnion s i) (MeasurableSet.iUnion hs))]

theorem isCountablyAdditive_of_measure (μ : Measure X)
    (h : ∀ s, MeasurableSet s → μ s = ENNReal.ofReal (size (E.obj s))) :
    E.IsCountablyAdditive := by
  rw [E.isCountablyAdditive_iff_size]
  intro s hs hm
  have hh := tendsto_measure_iUnion_atTop (μ := μ) hm
  simp_rw [Function.comp_def, h _ (hs _), h _ (MeasurableSet.iUnion hs)] at hh
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (size_nonneg _)] using
    (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hh


theorem size_obj_biUnion_finset {ι : Type*} {s : ι → Set X}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s)) (I : Finset ι) :
    size (E.obj (⋃ i ∈ I, s i)) = ∑ i ∈ I, size (E.obj (s i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert, E.size_obj_union (hs i)
      (I.measurableSet_biUnion fun _ _ => hs _), ih, Finset.sum_insert hi]
    exact disjoint_iUnion_right.mpr fun j =>
      disjoint_iUnion_right.mpr fun hj => hd (ne_of_mem_of_not_mem hj hi).symm

theorem IsCountablyAdditive.hasSum_size {E : Events X (End V)} (hE : E.IsCountablyAdditive)
    {ι : Type*} [Countable ι] {s : ι → Set X}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun i => size (E.obj (s i))) (size (E.obj (⋃ i, s i))) := by
  have h := (continuous_size.tendsto _).comp
    (E.tendsto_iff_tendsto_obj.mp (hE.tendsto_biUnion_finset hs))
  simp only [Function.comp_def, E.size_obj_biUnion_finset hs hd] at h
  exact h


open Classical in
/-- Length measure of events (zero if not countably additive). -/
def measure : Measure X :=
  if h : E.IsCountablyAdditive then
    Measure.ofMeasurable (fun s _ => ENNReal.ofReal (size (E.obj s))) (by simp)
      (fun _ hs hd => by
        rw [← (h.hasSum_size hs hd).tsum_eq]
        exact ENNReal.ofReal_tsum_of_nonneg (fun _ => size_nonneg _) (h.hasSum_size hs hd).summable)
  else 0

namespace IsCountablyAdditive

variable {E} (hE : E.IsCountablyAdditive)
include hE

theorem measure_apply (hs : MeasurableSet s) : E.measure s = ENNReal.ofReal (size (E.obj s)) := by
  rw [measure, _root_.dite_eq_left hE, Measure.ofMeasurable_apply _ hs]

theorem measure_univ : E.measure Set.univ = ENNReal.ofReal (len V) := by
  rw [hE.measure_apply MeasurableSet.univ, obj_univ, size_top]

end IsCountablyAdditive

instance : IsFiniteMeasure E.measure := by
  by_cases h : E.IsCountablyAdditive
  · exact ⟨by rw [h.measure_univ]; exact ENNReal.ofReal_lt_top⟩
  · rw [measure, _root_.dite_eq_right h]
    infer_instance

namespace IsCountablyAdditive

variable {E} (hE : E.IsCountablyAdditive)
include hE

theorem measureReal_apply (hs : MeasurableSet s) : E.measure.real s = size (E.obj s) := by
  rw [measureReal_def, hE.measure_apply hs, ENNReal.toReal_ofReal (size_nonneg _)]

theorem dist_eq (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (E s) (E t) = E.measure.real (s ∆ t) := by
  rw [hE.measureReal_apply (hs.symmDiff ht), E.dist_eq_size hs ht]


theorem measure_eq_zero (hs : MeasurableSet s) : E.measure s = 0 ↔ E s = 0 := by
  rw [← measureReal_eq_zero_iff, hE.measureReal_apply hs, size_eq_zero, obj_eq_bot]


theorem ae_measure : MeasureTheory.ae E.measure = E.ae := by
  ext s
  rw [MeasureTheory.mem_ae_iff, mem_ae]
  constructor
  · intro hs
    obtain ⟨t, hst, ht, h⟩ := exists_measurable_superset_of_null hs
    rw [hE.measure_eq_zero ht] at h
    exact ⟨_, ht.compl, by rw [E.compl ht, h, sub_zero], compl_subset_comm.mp hst⟩
  · rintro ⟨t, ht, h, hts⟩
    exact measure_mono_null (compl_subset_compl.mpr hts)
      (by rw [hE.measure_eq_zero ht.compl, E.compl ht, h, sub_self])

theorem measure_push (f : X → Y) (hf : Measurable f) :
    (E.push f hf).measure = Measure.map f E.measure :=
  Measure.ext fun _ hs => by
    rw [Measure.map_apply hf hs, (hE.push f hf).measure_apply hs, hE.measure_apply (hf hs),
      E.obj_push f hf hs]

theorem measure_eq_iff (μ : Measure X) :
    E.measure = μ ↔ ∀ s, MeasurableSet s → μ s = ENNReal.ofReal (size (E.obj s)) :=
  ⟨by rintro rfl; exact fun _ => hE.measure_apply, fun h =>
    Measure.ext fun _ hs => (hE.measure_apply hs).trans (h _ hs).symm⟩


section

variable {ι : Type*} [Countable ι] {s : ι → Set X}

theorem tendsto_obj_sup (hs : ∀ i, MeasurableSet (s i)) :
    Tendsto (fun I : Finset ι => I.sup (fun i => E.obj (s i))) atTop (𝓝 (E.obj (⋃ i, s i))) := by
  refine (E.tendsto_iff_tendsto_obj.mp (hE.tendsto_biUnion_finset hs)).congr fun I => ?_
  exact E.obj_biUnion_finset I fun _ _ => hs _

theorem tendsto_obj_inf (hs : ∀ i, MeasurableSet (s i)) :
    Tendsto (fun I : Finset ι => I.inf (fun i => E.obj (s i))) atTop (𝓝 (E.obj (⋂ i, s i))) := by
  let t (I : Finset ι) := ⋂ i ∈ I, s i
  have ht (I) : MeasurableSet (t I) := I.measurableSet_biInter fun _ _ => hs _
  have hm : Antitone t := fun _ _ h => biInter_subset_biInter_left h
  have heq : ⋂ I, t I = ⋂ i, s i := by
    apply Subset.antisymm
    · exact subset_iInter fun i => (iInter_subset t {i}).trans (by simp [t])
    · exact subset_iInter fun _ => subset_iInter₂ fun i _ => iInter_subset _ i
  rw [← heq]
  exact (E.tendsto_iff_tendsto_obj.mp (hE.tendsto_iInter ht hm)).congr fun I =>
    E.obj_biInter_finset I fun _ _ => hs _


theorem obj_iUnion_le_iff (hs : ∀ i, MeasurableSet (s i)) {U : Subobject V} :
    E.obj (⋃ i, s i) ≤ U ↔ ∀ i, E.obj (s i) ≤ U :=
  ⟨fun h _ => (E.obj_mono (subset_iUnion _ _) (MeasurableSet.iUnion hs)).trans h,
    fun h => le_of_tendsto' (hE.tendsto_obj_sup hs) fun _ => Finset.sup_le fun i _ => h i⟩

theorem le_obj_iInter_iff (hs : ∀ i, MeasurableSet (s i)) {U : Subobject V} :
    U ≤ E.obj (⋂ i, s i) ↔ ∀ i, U ≤ E.obj (s i) :=
  ⟨fun h i => h.trans (E.obj_mono (iInter_subset _ _) (hs i)),
    fun h => ge_of_tendsto' (hE.tendsto_obj_inf hs) fun _ => Finset.le_inf fun i _ => h i⟩

theorem obj_iUnion [SubobjectComplete C] (hs : ∀ i, MeasurableSet (s i)) :
    E.obj (⋃ i, s i) = ⨆ i, E.obj (s i) :=
  eq_of_forall_ge_iff fun _ => by rw [iSup_le_iff, hE.obj_iUnion_le_iff hs]

theorem obj_iInter [SubobjectComplete C] (hs : ∀ i, MeasurableSet (s i)) :
    E.obj (⋂ i, s i) = ⨅ i, E.obj (s i) :=
  eq_of_forall_le_iff fun _ => by rw [le_iInf_iff, hE.le_obj_iInter_iff hs]

end
end IsCountablyAdditive


variable {E} {F : Events X (End W)} {f : V ⟶ W}

namespace IsCountablyAdditive

variable {G : Set (Set X)} (hE : E.IsCountablyAdditive)
include hE

theorem intertwines (hF : F.IsCountablyAdditive) (hG : m = MeasurableSpace.generateFrom G)
    (h : ∀ s ∈ G, (E s).coeHom ≫ f = f ≫ (F s).coeHom) : E.Intertwines F f := by
  apply intertwines_of_measurable
  intro s hs
  induction s, hs using genInduction hG with
  | empty => simp
  | basic s hs _ => exact h s hs
  | compl s hs ih =>
    simp [E.compl hs, F.compl hs, Preadditive.sub_comp, Preadditive.comp_sub, ih]
  | inter s t hs ht ih jh =>
    rw [E.inter hs ht, F.inter hs ht, End.coeHom_mul, End.coeHom_mul, Category.assoc,
      ih, ← Category.assoc, jh, Category.assoc]
  | iUnion s hm hs ih =>
    have he : Continuous (fun a : End V => a.coeHom ≫ f) :=
      (RankMetric.lipschitzWith_post f).continuous
    have hf : Continuous (fun a : End W => f ≫ a.coeHom) :=
      (RankMetric.lipschitzWith_pre f).continuous
    exact tendsto_nhds_unique (((he.tendsto _).comp (hE hs hm)).congr ih)
      ((hf.tendsto _).comp (hF hs hm))


theorem invariant (hG : m = MeasurableSpace.generateFrom G) {U : Subobject V}
    (h : ∀ s ∈ G, U.push (E s).coeHom ≤ U) : E.Invariant U := by
  refine hE.all hG (fun a => U.push a.coeHom ≤ U) (by simp) h ?_ ?_ ?_
  · intro a ha
    rw [End.coeHom_sub, End.coeHom_one, sub_eq_add_neg]
    exact Subobject.push_add_le_same (by simp) (by simpa)
  · exact fun _ _ ha hb => Subobject.push_comp_le hb ha
  · intro a b hab h
    have hc : Continuous (fun a : End V => U.push a.coeHom) :=
      RankMetric.continuous_push_pair.comp
        ((show Continuous End.coeHom from continuous_id).prodMk continuous_const)
    exact le_of_tendsto' ((hc.tendsto _).comp hab) h

theorem of_size_le (h : ∀ s, MeasurableSet s → size (F.obj s) ≤ size (E.obj s)) :
    F.IsCountablyAdditive := by
  rw [isCountablyAdditive_iff_empty]
  intro s hs hm hemp
  have he := (isCountablyAdditive_iff_empty.mp hE) s hs hm hemp
  rw [tendsto_zero_iff_norm_tendsto_zero] at he ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => h _ (hs i)) he


theorem measure_le (h : ∀ s, MeasurableSet s → size (F.obj s) ≤ size (E.obj s)) :
    F.measure ≤ E.measure :=
  Measure.le_iff.mpr fun s hs => by
    rw [(hE.of_size_le h).measure_apply hs, hE.measure_apply hs]
    exact ENNReal.ofReal_le_ofReal (h s hs)

end IsCountablyAdditive

theorem Intertwines.size_le_of_mono [Mono f] (hf : E.Intertwines F f) (s) :
    size (E.obj s) ≤ size (F.obj s) := by
  rw [← size_push_of_mono f]
  exact size_mono (hf.push_le s)

theorem Intertwines.size_le_of_epi [Epi f] (hf : E.Intertwines F f) (s) :
    size (F.obj s) ≤ size (E.obj s) := by
  rw [← hf.push_obj_of_epi]
  exact size_push_le ..

namespace IsCountablyAdditive

theorem of_mono [Mono f] (hF : F.IsCountablyAdditive) (hf : E.Intertwines F f) :
    E.IsCountablyAdditive := hF.of_size_le fun s _ => hf.size_le_of_mono s

theorem of_epi [Epi f] (hE : E.IsCountablyAdditive) (hf : E.Intertwines F f) :
    F.IsCountablyAdditive := hE.of_size_le fun s _ => hf.size_le_of_epi s

theorem measure_le_of_mono [Mono f] (hF : F.IsCountablyAdditive) (hf : E.Intertwines F f) :
    E.measure ≤ F.measure := hF.measure_le fun s _ => hf.size_le_of_mono s

theorem measure_le_of_epi [Epi f] (hE : E.IsCountablyAdditive) (hf : E.Intertwines F f) :
    F.measure ≤ E.measure := hE.measure_le fun s _ => hf.size_le_of_epi s


variable {U : Subobject V} (hE : E.IsCountablyAdditive)
include hE

theorem restrict (h : E.Invariant U) : (E.restrict h).IsCountablyAdditive :=
  hE.of_mono (E.intertwines_restrict h)

theorem quot (h : E.Invariant U) : (E.quot h).IsCountablyAdditive :=
  hE.of_epi (E.intertwines_quot h)

theorem cond (s) : (E.cond s).IsCountablyAdditive :=
  hE.of_mono (E.intertwines_cond s)

theorem measure_cond (hs : MeasurableSet s) :
    (E.cond s).measure = E.measure.restrict s := by
  refine Measure.ext fun t ht => ?_
  rw [(hE.cond s).measure_apply ht, Measure.restrict_apply ht,
    hE.measure_apply (ht.inter hs), E.obj_inter ht hs, inf_comm, ← E.cond_obj_push s t,
    size_push_of_mono]

end IsCountablyAdditive

section Exact

variable {Z : C} {G : Events X (End Z)} {g : W ⟶ Z} [Mono f] [Epi g]
  (hf : E.Intertwines F f) (hg : F.Intertwines G g)
  (hex : imageSubobject f = kernelSubobject g)

include hf hg hex

theorem size_obj_exact (s) : size (F.obj s) = size (E.obj s) + size (G.obj s) := by
  rw [← size_push_of_mono f (E.obj s), hf.push_obj, hex, inf_comm, ← hg.push_obj_of_epi,
    size_inf_add_size_push]

theorem IsCountablyAdditive.of_exact (hE : E.IsCountablyAdditive) (hG : G.IsCountablyAdditive) :
    F.IsCountablyAdditive := by
  rw [isCountablyAdditive_iff_size] at hE hG ⊢
  intro s hs hm
  simp_rw [size_obj_exact hf hg hex]
  exact (hE s hs hm).add (hG s hs hm)


theorem IsCountablyAdditive.measure_exact (hF : F.IsCountablyAdditive) :
    F.measure = E.measure + G.measure := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.add_apply, hF.measure_apply hs, (hF.of_mono hf).measure_apply hs,
    (hF.of_epi hg).measure_apply hs, size_obj_exact hf hg hex,
    ENNReal.ofReal_add (size_nonneg _) (size_nonneg _)]

end Exact

theorem IsCountablyAdditive.measure_restrict_add_measure_quot (hE : E.IsCountablyAdditive)
    {U : Subobject V} (h : E.Invariant U) :
    (E.restrict h).measure + (E.quot h).measure = E.measure :=
  (hE.measure_exact (E.intertwines_restrict h) (E.intertwines_quot h)
    (by rw [Subobject.image_arrow, Subobject.kernel_proj])).symm

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
