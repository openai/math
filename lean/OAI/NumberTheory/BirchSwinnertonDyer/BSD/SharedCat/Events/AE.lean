module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Marginal
public import Mathlib.Order.Filter.CountableInter

/-!
# Almost-everywhere filter of events

`E.ae`: a predicate holds almost everywhere if it holds on some measurable event of value 1.
For countably additive events with values in Hausdorff ring, and functions to a space with
measurable diagonal, `E.push` along two functions agrees iff the functions agree almost
everywhere. This strong feature of projection-valued measures follows by uniqueness of joint
events.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

namespace BSD.SharedCat.Events

variable {X Y Z : Type*} {m : MeasurableSpace X} [MeasurableSpace Y] [MeasurableSpace Z]
variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
variable (E : Events X R) {s t : Set X}

/-- Almost everywhere filter. -/
def ae : Filter X where
  sets := {s | ∃ t, MeasurableSet t ∧ E t = 1 ∧ t ⊆ s}
  univ_sets := ⟨_, .univ, E.univ, Subset.rfl⟩
  sets_of_superset := by
    rintro _ _ ⟨t, ht, he, h⟩ h'
    exact ⟨t, ht, he, h.trans h'⟩
  inter_sets := by
    rintro _ _ ⟨s, hs, he, h⟩ ⟨t, ht, he', h'⟩
    exact ⟨_, hs.inter ht, by rw [E.inter hs ht, he, he', mul_one], inter_subset_inter h h'⟩

theorem mem_ae : s ∈ E.ae ↔ ∃ t, MeasurableSet t ∧ E t = 1 ∧ t ⊆ s :=
  Iff.rfl

theorem mem_ae_iff (hs : MeasurableSet s) : s ∈ E.ae ↔ E s = 1 := by
  refine ⟨?_, fun he => ⟨_, hs, he, Subset.rfl⟩⟩
  rintro ⟨t, _, he, h⟩
  simpa [he] using E.mul_of_subset h hs

theorem eventually_iff {p : X → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᶠ x in E.ae, p x) ↔ E {x | p x} = 1 :=
  E.mem_ae_iff hp

theorem compl_mem_ae_iff (hs : MeasurableSet s) : sᶜ ∈ E.ae ↔ E s = 0 := by
  rw [E.mem_ae_iff hs.compl, E.compl hs, sub_eq_self]

theorem zero_of_compl_mem_ae (h : sᶜ ∈ E.ae) : E s = 0 := by
  by_cases hs : MeasurableSet s
  · exact (E.compl_mem_ae_iff hs).mp h
  · exact E.not_measurable hs

instance [Nontrivial R] : NeBot E.ae :=
  ⟨fun h => zero_ne_one
    (E.empty.symm.trans ((E.mem_ae_iff .empty).mp (empty_mem_iff_bot.mpr h)))⟩

theorem eventuallyLE_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    s ≤ᶠ[E.ae] t ↔ E s * E t = E s := by
  have h : s ≤ᶠ[E.ae] t ↔ (s \ t)ᶜ ∈ E.ae := by
    change {x | x ∈ s → x ∈ t} ∈ E.ae ↔ _
    rw [show {x | x ∈ s → x ∈ t} = (s \ t)ᶜ by ext; simp]
  rw [h, E.compl_mem_ae_iff (hs.diff ht), E.sdiff hs ht, E.inter hs ht, sub_eq_zero, eq_comm]

theorem eventuallyEq_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    s =ᶠ[E.ae] t ↔ E s = E t := by
  constructor
  · intro h
    exact ((E.eventuallyLE_iff hs ht).mp h.le).symm.trans
      ((E.commute _ _).eq.trans ((E.eventuallyLE_iff ht hs).mp h.symm.le))
  · intro h
    exact EventuallyLE.antisymm
      ((E.eventuallyLE_iff hs ht).mpr (by rw [h, E.mul_self]))
      ((E.eventuallyLE_iff ht hs).mpr (by rw [h, E.mul_self]))

theorem tendsto_push_ae {f : X → Y} (hf : Measurable f) :
    Tendsto f E.ae (E.push f hf).ae := by
  rintro s ⟨t, ht, he, h⟩
  exact ⟨_, hf ht, by rwa [push_apply _ _ _ ht] at he, preimage_mono h⟩

theorem ae_map_le (φ : R →+* S) : (E.map φ).ae ≤ E.ae := by
  rintro s ⟨t, ht, he, h⟩
  exact ⟨t, ht, by simp [he], h⟩

theorem push_congr {f g : X → Y} (hf : Measurable f) (hg : Measurable g) (h : f =ᶠ[E.ae] g) :
    E.push f hf = E.push g hg := by
  ext s hs
  rw [push_apply _ _ _ hs, push_apply _ _ _ hs, ← E.eventuallyEq_iff (hf hs) (hg hs)]
  exact h.fun_comp s

namespace IsCountablyAdditive

variable {E} [TopologicalSpace R] [T2Space R]

theorem push_eq_iff [MeasurableEq Y] (hE : E.IsCountablyAdditive)
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    E.push f hf = E.push g hg ↔ f =ᶠ[E.ae] g := by
  refine ⟨fun h => ?_, E.push_congr hf hg⟩
  have hp : E.push _ (hf.prodMk hg) = E.push _ (hf.prodMk hf) :=
    (hE.push _ _).ext_prod (hE.push _ _) (by simp) (by simpa using h.symm)
  apply (E.eventually_iff (measurableSet_eq_fun hf hg)).mpr
  exact (E.push_apply _ (hf.prodMk hg) measurableSet_diagonal).symm.trans (by
    rw [hp, push_apply _ _ _ measurableSet_diagonal]
    rw [show (fun x => (f x, f x)) ⁻¹' diagonal Y = Set.univ by ext; simp, E.univ])

/-- For measurable events of value zero, the union has value zero. No continuity needed. -/
theorem iUnion_null (hE : E.IsCountablyAdditive) {ι : Type*} [Countable ι]
    {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i)) (h : ∀ i, E (f i) = 0) :
    E (⋃ i, f i) = 0 := by
  classical
  refine tendsto_nhds_unique (hE.tendsto_biUnion_finset hf)
    (tendsto_const_nhds.congr fun I => Eq.symm ?_)
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I _ ih =>
    have hI := I.measurableSet_biUnion (fun j _ => hf j)
    rw [Finset.set_biUnion_insert, E.union (hf i) hI, E.inter (hf i) hI, ih, h]
    simp

theorem countableInterFilter (hE : E.IsCountablyAdditive) : CountableInterFilter E.ae := by
  constructor
  intro P hP h
  have : Countable P := hP
  choose t ht he hs using fun p : P => E.mem_ae.mp (h p p.2)
  refine ⟨_, .iInter ht, ?_, subset_sInter fun p hp =>
    iInter_subset_of_subset ⟨p, hp⟩ (hs ⟨p, hp⟩)⟩
  have hz := hE.iUnion_null (fun i => (ht i).compl) (fun i => by rw [E.compl (ht i), he, sub_self])
  rwa [← compl_iInter, E.compl (.iInter ht), sub_eq_zero, eq_comm] at hz

variable [SeparatelyContinuousMul R] {ι : Type*} [Countable ι] {f : ι → Set X} {a b : R}

theorem eq_of_ae_cover (hE : E.IsCountablyAdditive)
    (hf : ∀ i, MeasurableSet (f i)) (hu : (⋃ i, f i) ∈ E.ae)
    (h : ∀ i, a * E (f i) = b * E (f i)) : a = b := by
  simpa [(E.mem_ae_iff (.iUnion hf)).mp hu] using hE.mul_iUnion_eq hf h

theorem mul_eq_of_ae_cover (hE : E.IsCountablyAdditive)
    (hf : ∀ i, MeasurableSet (f i)) (hs : MeasurableSet s) (hu : s ≤ᶠ[E.ae] ⋃ i, f i)
    (h : ∀ i, a * E (f i) = b * E (f i)) :
    a * E s = b * E s := by
  let t := ⋃ i, f i
  have he : E t * E s = E s :=
    (E.commute _ _).eq.trans ((E.eventuallyLE_iff hs (.iUnion hf)).mp hu)
  rw [← he, ← mul_assoc, ← mul_assoc b, hE.mul_iUnion_eq hf h]

end IsCountablyAdditive

/-! ### Measurable embeddings -/

/-- Pull back along a measurable embedding of full event. -/
def pull {f : Y → X} (hf : MeasurableEmbedding f) (h : E (range f) = 1) : Events Y R where
  toFun s := E (f '' s)
  not_measurable' hs := E.not_measurable <| mt hf.measurableSet_image.mp hs
  univ' := by rwa [image_univ]
  compl' {s} hs := by
    rw [show sᶜ = Set.univ \ s by ext; simp, image_sdiff hf.injective, image_univ,
      E.sdiff_of_subset (hf.measurableSet_image' hs) hf.measurableSet_range
        (image_subset_range _ _), h]
  inter' hs ht := by
    rw [image_inter hf.injective, E.inter (hf.measurableSet_image' hs) (hf.measurableSet_image' ht)]

@[simp] theorem pull_apply {f : Y → X} (hf : MeasurableEmbedding f) (h) (s) :
    E.pull hf h s = E (f '' s) := rfl

@[simp] theorem push_pull {f : Y → X} (hf : MeasurableEmbedding f) (h) :
    (E.pull hf h).push _ hf.measurable = E := by
  ext s hs
  rw [push_apply _ _ _ hs, pull_apply, image_preimage_eq_inter_range,
    E.inter hs hf.measurableSet_range, h, mul_one]

theorem IsCountablyAdditive.pull [TopologicalSpace R] {E : Events X R} (hE : E.IsCountablyAdditive)
    {f : Y → X} (hf : MeasurableEmbedding f) (h) :
    (E.pull hf h).IsCountablyAdditive := by
  intro s hs hm
  rw [pull_apply, image_iUnion]
  exact hE (fun i => hf.measurableSet_image' (hs i)) fun _ _ hij => image_mono (hm hij)

theorem push_image {f : X → Y} (hf : MeasurableEmbedding f) (s : Set X) :
    E.push _ hf.measurable (f '' s) = E s := by
  by_cases hs : MeasurableSet s
  · rw [push_apply _ _ _ (hf.measurableSet_image' hs), preimage_image_eq _ hf.injective]
  · simp [hs, mt hf.measurableSet_image.mp hs]

theorem push_range {f : X → Y} (hf : MeasurableEmbedding f) :
    E.push _ hf.measurable (range f) = 1 := by
  simpa using E.push_image hf Set.univ

@[simp] theorem pull_push {f : X → Y} (hf : MeasurableEmbedding f) :
    (E.push _ hf.measurable).pull hf (E.push_range hf) = E :=
  ext fun s _ => E.push_image hf s

theorem push_injective {f : X → Y} (hf : MeasurableEmbedding f) :
    Function.Injective (fun E : Events X R => E.push _ hf.measurable) :=
  fun E F he => ext fun _ _ => by
    rw [← E.push_image hf, ← F.push_image hf]
    exact DFunLike.congr_fun he _

theorem map_ae_of_embedding {f : X → Y} (hf : MeasurableEmbedding f) :
    Filter.map f E.ae = (E.push _ hf.measurable).ae := by
  refine le_antisymm (E.tendsto_push_ae _) ?_
  rintro t ⟨s, hs, he, h⟩
  exact ⟨_, hf.measurableSet_image' hs, (E.push_image hf s).trans he, image_subset_iff.mpr h⟩

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
