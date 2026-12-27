module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Clip

/-!
# Apartments from events

Given events represented as subobjects (more generally in a length lattice),
measurable functions supply flags and flag arithmetic acts pointwise.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
open P2 SharedCat MeasureTheory Set
open scoped BigOperators

variable (L : Type*) [CompleteLattice L] [MetricSpace L] [LengthLattice L]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Realization of events in a length lattice. -/
structure Studio (μ : Measure Ω) where
  event : Set Ω → L
  total : event univ = ⊤
  mass {s} (hs : MeasurableSet s) : size (event s) = μ.real s
  inter {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    event (s ∩ t) = event s ⊓ event t
  union {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    event (s ∪ t) = event s ⊔ event t

namespace Studio

variable {L} {μ : Measure Ω} (S : Studio L μ)

lemma empty : S.event ∅ = ⊥ := size_eq_zero.mp (by rw [S.mass .empty]; simp)

lemma mono {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    S.event s ≤ S.event t := by
  rw [← inf_eq_left, ← S.inter hs ht, inter_eq_self_of_subset_left h]

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {g : Ω → Ω'}

def via (hg : MeasurePreserving g μ ν) : Studio L ν where
  event s := S.event (g ⁻¹' s)
  total := S.total
  mass hs := by
    rw [S.mass (hg.measurable hs), Measure.real, hg.measure_preimage hs.nullMeasurableSet]
    rfl
  inter hs ht := S.inter (hg.measurable hs) (hg.measurable ht)
  union hs ht := S.union (hg.measurable hs) (hg.measurable ht)

variable {B : Type*} [CompleteLattice B] [MetricSpace B] [LengthLattice B]
  (b : BoundedLatticeHom L B) (hb : ∀ x, size (b x) = size x)

def across : Studio B μ where
  event s := b (S.event s)
  total := by rw [S.total, map_top]
  mass hs := by rw [hb, S.mass hs]
  inter hs ht := by rw [S.inter hs ht, map_inf]
  union hs ht := by rw [S.union hs ht, map_sup]

variable [IsFiniteMeasure μ]

open Filter in
lemma down {I : Type*} [LinearOrder I] [Nonempty I]
    [IsCountablyGenerated (atTop : Filter I)]
    {s : I → Set Ω} (ha : Antitone s) (hs : ∀ i, MeasurableSet (s i))
    {t} (ht : MeasurableSet t) (eq : ⋂ i, s i = t) :
    S.event t = ⨅ i, S.event (s i) := by
  subst t
  apply eq_of_le_of_size_le (le_iInf fun i => S.mono ht (hs i) (iInter_subset ..))
  rw [S.mass ht, Measure.real]
  refine ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (hs i).nullMeasurableSet) ha
      ⟨Classical.ofNonempty, measure_ne_top _ _⟩)) (.of_forall fun i => ?_)
  exact (size_mono (iInf_le _ i)).trans_eq (S.mass (hs i))

open Classical in
def flag (f : Ω → ℝ) : Score L :=
  if hf : Measurable f then
    have h (t) : MeasurableSet (f ⁻¹' Ici t) := hf measurableSet_Ici
    have m : Antitone (fun t => f ⁻¹' Ici t) :=
      fun _ _ ht => preimage_mono (Ici_subset_Ici.mpr ht)
    { level := fun t => S.event (f ⁻¹' Ici t)
      left := by
        intro t
        trans ⨅ b : Iio t, S.event (f ⁻¹' Ici b)
        swap
        · exact iInf_subtype ..
        refine S.down (s := fun i : Iio t => f ⁻¹' Ici i) (fun _ _ h => m h)
          (fun i => h i) (h t) ?_
        ext x
        simp only [mem_iInter, mem_preimage, mem_Ici, Subtype.forall]
        exact ⟨fun ha => le_of_forall_lt_imp_le_of_dense ha,
          fun h i hi => hi.le.trans h⟩
      exhaustive := by
        apply eq_of_le_of_size_le le_top
        rw [← S.total, S.mass .univ, ← show (⋃ t, f ⁻¹' Ici t) = univ by
          ext; simp; exact ⟨_, le_rfl⟩]
        refine le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
          (tendsto_measure_iUnion_atBot m)) (.of_forall fun t => ?_)
        exact (S.mass (h t)).symm.le.trans (size_mono (le_iSup_of_le t le_rfl))
      separates := by
        rw [← S.empty, ← S.down m h .empty]
        ext; simp [exists_gt] }
  else 0

variable {f r : Ω → ℝ}

lemma level (hf : Measurable f) (t) : (S.flag f).level t = S.event (f ⁻¹' Ici t) := by
  rw [flag, _root_.dite_eq_left hf]

theorem flag_via [IsFiniteMeasure ν] (hg : MeasurePreserving g μ ν)
    {p : Ω' → ℝ} (hp : Measurable p) :
    (S.via hg).flag p = S.flag (fun x => p (g x)) := by
  ext t
  rw [level _ hp, S.level (by have := hg.measurable; fun_prop)]
  rfl

theorem level_across (hf : Measurable f) (t) :
    ((S.across b hb).flag f).level t = b ((S.flag f).level t) := by
  rw [level _ hf, level _ hf]
  rfl

@[simp] theorem flag_const (a : ℝ) : S.flag (fun _ => a) = Score.const a := by
  ext t
  rw [S.level measurable_const, Score.level_const, preimage_const]
  split <;> simp_all [S.empty, S.total]

theorem flag_smul (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c) :
    S.flag (fun x => c * f x) = (S.flag f).scale c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [Score.zero_eq]
  ext t
  rw [S.level (by fun_prop), Score.level_scale _ hc, S.level hf]
  congr 1
  ext; simp [div_le_iff₀' hc]

variable [CompleteSpace L]

theorem flag_add (hf : Measurable f) (hr : Measurable r) :
    S.flag (fun x => f x + r x) = S.flag f + S.flag r := by
  symm
  rw [Score.add_eq_iff']
  intro a c
  have hx : MeasurableSet (f ⁻¹' Ici a) := hf measurableSet_Ici
  have hy : MeasurableSet (r ⁻¹' Ici c) := hr measurableSet_Ici
  rw [S.level hf, S.level hr, S.level (by fun_prop), ← S.inter hx hy, ← S.union hx hy]
  have h : MeasurableSet ((fun x => f x + r x) ⁻¹' Ici (a + c)) :=
    (hf.add hr) measurableSet_Ici
  constructor
  · exact S.mono (hx.inter hy) h fun x h => show a + c ≤ f x + r x from add_le_add h.1 h.2
  · refine S.mono h (hx.union hy) fun x (h : a + c ≤ f x + r x) => ?_
    rw [mem_union, mem_preimage, mem_preimage, mem_Ici, mem_Ici]
    by_contra! hh
    linarith [hh.1, hh.2]

theorem flag_min (hf : Measurable f) (hr : Measurable r) :
    S.flag (fun x => min (f x) (r x)) = S.flag f ⊓ S.flag r := by
  ext t
  rw [S.level (by fun_prop), Score.level_inf, S.level hf, S.level hr,
    ← S.inter (hf measurableSet_Ici) (hr measurableSet_Ici)]
  congr 1
  ext; simp

theorem flag_max (hf : Measurable f) (hr : Measurable r) :
    S.flag (fun x => max (f x) (r x)) = S.flag f ⊔ S.flag r := by
  ext t
  rw [S.level (by fun_prop), Score.level_sup, S.level hf, S.level hr,
    ← S.union (hf measurableSet_Ici) (hr measurableSet_Ici)]
  congr 1
  ext; simp

theorem flag_clip (hf : Measurable f) (h) :
    S.flag (fun x => Gaussian.clip h (f x)) = clip h (S.flag f) := by
  rw [clip]
  unfold Gaussian.clip
  rw [S.flag_max measurable_const (by fun_prop), S.flag_min measurable_const hf,
    flag_const, flag_const, sup_comm, inf_comm]

theorem law (hf : Measurable f) : (S.flag f).law = μ.map f := by
  refine Score.ext_real_Ici fun t => ?_
  rw [Score.law_Ici, S.level hf, S.mass (hf measurableSet_Ici), Measure.real, Measure.real,
    Measure.map_apply hf measurableSet_Ici]

theorem pair (hf : Measurable f) (hr : Measurable r) :
    (S.flag f).pair (S.flag r) = μ.map (fun x => (f x, r x)) := by
  have p : Measurable fun x => (f x, r x) := hf.prodMk hr
  refine Score.ext_real_rect fun a b => ?_
  rw [Score.pair_rect, S.level hf, S.level hr,
    ← S.inter (hf measurableSet_Ici) (hr measurableSet_Ici),
    S.mass ((hf measurableSet_Ici).inter (hr measurableSet_Ici)), Measure.real, Measure.real,
    Measure.map_apply p (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem trace (hf : Measurable f) : (S.flag f).trace = ∫ x, f x ∂μ := by
  rw [Score.trace, S.law hf, integral_map hf.aemeasurable (by fun_prop)]

theorem inner (hf : Measurable f) (hr : Measurable r) :
    (S.flag f).inner (S.flag r) = ∫ x, f x * r x ∂μ := by
  rw [Score.inner, S.pair hf hr, integral_map (by fun_prop) (by fun_prop)]

theorem l2_iff (hf : Measurable f) : (S.flag f).L2 ↔ MemLp f 2 μ := by
  rw [Score.L2, S.law hf, memLp_map_measure_iff (by fun_prop) hf.aemeasurable]
  rfl

theorem deg_expect {I : Type*} [Fintype I] {f : I → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (hm : ∀ i, (S.flag (f i)).L2) (U : L) :
    (𝔼 i, (S.flag (f i)).deg U) ≤ (S.flag (fun x => 𝔼 i, f i x)).deg U := by
  classical
  have mes (s : Finset I) : Measurable fun x => ∑ i ∈ s, f i x := by fun_prop
  have aux (s : Finset I) : (S.flag (fun x => ∑ i ∈ s, f i x)).L2 ∧
      ∑ i ∈ s, (S.flag (f i)).deg U ≤ (S.flag (fun x => ∑ i ∈ s, f i x)).deg U := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, flag_const, Score.deg_const]
      exact ⟨Score.L2.const _, by simp⟩
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha, S.flag_add (hf a) (mes s)]
      exact ⟨(hm a).add ih.1, (add_le_add le_rfl ih.2).trans
        (Score.deg_add (hm a).l1 ih.1.l1 U)⟩
  have hp : 0 ≤ (Finset.univ.card (α := I) : ℝ)⁻¹ := by positivity
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [S.flag_smul (mes _) hp, Score.deg_scale _ hp]
  exact mul_le_mul_of_nonneg_left (aux _).2 hp

end Studio

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
