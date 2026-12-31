module

public import OAI.NumberTheory.Langlands.UFrame.SpotSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform fields

For bounded measured fields of a given phase, uniformly across widths.
Stronger API than `Tame` to allow pointwise manipulations; also representatives.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Filter MeasureTheory
open scoped Topology

variable {I E F : Type} {X Y : I → Type} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]

section
variable [TopologicalSpace E] [TopologicalSpace F]
variable {f g : ∀ i, X i → E} {y : ∀ i, X i → F}

structure Calm (f : ∀ i, X i → E) : Prop where
  compact : ∃ K : Set E, IsCompact K ∧ ∀ i x, f i x ∈ K
  meas (i) : StronglyMeasurable (f i)

namespace Calm

lemma congr (h : Calm f) (e : ∀ i x, f i x = g i x) : Calm g := by
  simpa [show f = g by funext; exact e _ _] using h

lemma tame (h : Calm f) {U : UFrame I} {μ : ∀ i, Measure (X i)} : U.Tame μ f := by
  obtain ⟨K, hK, hk⟩ := h.compact
  exact ⟨⟨K, hK, .of_forall fun _ => .of_forall (hk _)⟩,
    .of_forall fun _ => (h.meas _).aestronglyMeasurable⟩

lemma tendsto [Nonempty E] [T2Space E] (h : Calm f)
    {U : UFrame I} {μ : ∀ i, Measure (X i)} (w : U.Spot μ) :
    Tendsto (fun z => f z.1 z.2) w.f (𝓝 (w.eval f)) := h.tame.tendsto w

lemma const (x : E) : Calm (fun (i : I) (_ : X i) => x) :=
  ⟨⟨{x}, isCompact_singleton, fun _ _ => rfl⟩, fun _ => stronglyMeasurable_const⟩

lemma pull (hf : Calm f) {p : ∀ i, Y i → X i} (hp : ∀ i, Measurable (p i)) :
    Calm (fun i z => f i (p i z)) := by
  obtain ⟨K, hK, hk⟩ := hf.compact
  exact ⟨⟨K, hK, fun _ _ => hk _ _⟩, fun i => (hf.meas i).comp_measurable (hp i)⟩

lemma comp (hf : Calm f) {r : E → F} (hr : Continuous r) :
    Calm (fun i x => r (f i x)) := by
  obtain ⟨K, hK, hk⟩ := hf.compact
  exact ⟨⟨_, hK.image hr, fun _ _ => ⟨_, hk _ _, rfl⟩⟩,
    fun i => hr.comp_stronglyMeasurable (hf.meas i)⟩

lemma pair (hf : Calm f) (hy : Calm y) :
    Calm (fun i x => (f i x, y i x)) := by
  obtain ⟨K, hK, hk⟩ := hf.compact
  obtain ⟨L, hL, hl⟩ := hy.compact
  exact ⟨⟨_, hK.prod hL, fun _ _ => ⟨hk _ _, hl _ _⟩⟩,
    fun i => (hf.meas i).prodMk (hy.meas i)⟩

lemma comp₂ (hf : Calm f) (hy : Calm y) {G : Type} [TopologicalSpace G]
    {r : E → F → G} (hr : Continuous fun z : E × F => r z.1 z.2) :
    Calm (fun i x => r (f i x) (y i x)) :=
  (hf.pair hy).comp hr

lemma add [Add E] [ContinuousAdd E] (hf : Calm f) (hg : Calm g) :
    Calm (fun i x => f i x + g i x) :=
  hf.comp₂ hg continuous_add

lemma sub [Sub E] [ContinuousSub E] (hf : Calm f) (hg : Calm g) :
    Calm (fun i x => f i x - g i x) :=
  hf.comp₂ hg continuous_sub

lemma mul [Mul E] [ContinuousMul E] (hf : Calm f) (hg : Calm g) :
    Calm (fun i x => f i x * g i x) :=
  hf.comp₂ hg continuous_mul

lemma smul [SMul E F] [ContinuousSMul E F] (hf : Calm f) (hy : Calm y) :
    Calm (fun i x => f i x • y i x) :=
  hf.comp₂ hy continuous_smul

lemma neg [Neg E] [ContinuousNeg E] (hf : Calm f) :
    Calm (fun i x => -f i x) :=
  hf.comp continuous_neg

lemma sum [AddCommMonoid E] [ContinuousAdd E] {ι : Type}
    {x : ι → ∀ i, X i → E} (s : Finset ι) (h : ∀ j ∈ s, Calm (x j)) :
    Calm (fun i y => ∑ j ∈ s, x j i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (I := I) (X := X) (0 : E)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

lemma pi {ι : Type} [Finite ι] {E : ι → Type} [∀ j, TopologicalSpace (E j)] [∀ j, Nonempty (E j)]
    (f : ∀ i, X i → ∀ j, E j)
    (hf : ∀ j, Calm (fun i x => f i x j)) : Calm f := by
  classical
  let := Fintype.ofFinite ι
  have (s : Finset ι) : ∃ g : ∀ i, X i → ∀ j, E j,
      Calm g ∧ ∀ i x, ∀ j ∈ s, g i x j = f i x j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, const (Classical.ofNonempty), by simp⟩
    | @insert j s hj ih =>
      obtain ⟨g, hg, he⟩ := ih
      refine ⟨_, (hg.pair (hf j)).comp (continuous_update j), ?_⟩
      intro i x l hl
      rcases Finset.mem_insert.mp hl with rfl | h
      · exact Function.update_self ..
      · rw [Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ h))]
        exact he i x l h
  obtain ⟨g, hg, he⟩ := this Finset.univ
  simpa [show g = f by funext; exact he _ _ _ (by simp)] using hg

lemma ite (hf : Calm f) (hg : Calm g) {p : ∀ i, X i → Prop} [∀ i x, Decidable (p i x)]
    (hp : ∀ i, MeasurableSet {x | p i x}) :
    Calm (fun i x => if p i x then f i x else g i x) := by
  obtain ⟨K, hK, hk⟩ := hf.compact
  obtain ⟨L, hL, hl⟩ := hg.compact
  refine ⟨⟨_, hK.union hL, fun i x => ?_⟩, fun i =>
    (hf.meas i).ite (hp i) (hg.meas i)⟩
  split
  · exact .inl (hk _ _)
  · exact .inr (hl _ _)

lemma indicator [Zero E] (hf : Calm f) {s : ∀ i, Set (X i)} (hs : ∀ i, MeasurableSet (s i)) :
    Calm (fun i => (s i).indicator (f i)) := by
  classical
  exact hf.ite (const 0) hs

end Calm
end

namespace Calm

lemma div_const {f : ∀ i, X i → ℝ} (h : Calm f) (a : ℝ) :
    Calm (fun i x => f i x / a) := h.comp (continuous_id'.div_const a)

lemma pow {f : ∀ i, X i → ℝ} (h : Calm f) (n : ℕ) :
    Calm (fun i x => (f i x)^n) := h.comp (continuous_pow _)

lemma min {f g : ∀ i, X i → ℝ} (h : Calm f) (k : Calm g) :
    Calm (fun i x => min (f i x) (g i x)) := h.comp₂ k continuous_min

variable [NormedAddCommGroup E] {f : ∀ i, X i → E}

lemma of_bound [ProperSpace E] (hf : ∀ i, StronglyMeasurable (f i))
    (C : ℝ) (hb : ∀ i x, ‖f i x‖ ≤ C) : Calm f :=
  ⟨⟨_, isCompact_closedBall 0 C, by simpa using hb⟩, hf⟩

lemma bound (hf : Calm f) : ∃ C : ℝ, ∀ i x, ‖f i x‖ ≤ C := by
  obtain ⟨_, hK, hk⟩ := hf.compact
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  exact ⟨C, fun _ _ => hC _ (hk _ _)⟩

lemma integrable (hf : Calm f) (i) {μ : Measure (X i)} [IsFiniteMeasure μ] :
    Integrable (f i) μ := by
  obtain ⟨C,h⟩ := hf.bound
  exact (integrable_const C).mono' (hf.meas i).aestronglyMeasurable (.of_forall (h i))

lemma abs {f : ∀ i, X i → ℝ} (hf : Calm f) : ∃ C : ℝ, ∀ i x, |f i x| ≤ C := hf.bound

/-- Replace a tame field, making bounds uniform and pointwise. -/
lemma of_tame [ProperSpace E] {U : UFrame I} {μ : ∀ i, Measure (X i)} (h : U.Tame μ f) :
    ∃ g, Calm g ∧ ∀ᶠ i in U.f, f i =ᵐ[μ i] g i := by
  obtain ⟨C,hC⟩ := h.bound
  have hall (i) : ∃ g : X i → E, StronglyMeasurable g ∧ (∀ x, ‖g x‖ ≤ |C|) ∧
      (AEStronglyMeasurable (f i) (μ i) → (∀ᵐ x ∂μ i, ‖f i x‖ ≤ C) →
        f i =ᵐ[μ i] g) := by
    by_cases h : AEStronglyMeasurable (f i) (μ i)
    · let v := h.mk _
      have hv : StronglyMeasurable v := h.stronglyMeasurable_mk
      refine ⟨fun x => if ‖v x‖ ≤ C then v x else 0,
        hv.ite (measurableSet_le hv.norm.measurable measurable_const)
          stronglyMeasurable_const, fun x => ?_, fun _ hb => ?_⟩
      · dsimp only
        split
        · exact le_trans (by assumption) (le_abs_self C)
        · simp
      · have he : f i =ᵐ[μ i] v := h.ae_eq_mk
        filter_upwards [he,hb] with x hx hk
        simp [← hx,hk]
    · exact ⟨fun _ => 0, stronglyMeasurable_const, by simp, fun hi => (h hi).elim⟩
  choose g hm hb he using hall
  refine ⟨g, of_bound hm _ hb, ?_⟩
  filter_upwards [h.meas,hC] with i hi hk using he i hi hk

end Calm

end OAI.NumberTheory.Langlands.BlochKato.SW

/-!
# Piecewise inputs

Countable-valued phases with measurable fibers, without measurability
assumptions on target. For gates and matrices on finite alphabets which
are employed through the coarse labels.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SW

variable {X Y Z : Type} [MeasurableSpace X]

structure Crisp (f : X → Y) : Prop where
  range : (Set.range f).Countable
  fiber (y) : MeasurableSet {x | f x = y}

namespace Crisp

variable {f : X → Y}

lemma const (y : Y) : Crisp (fun _ : X => y) := by
  exact ⟨Set.countable_singleton y |>.mono (by rintro _ ⟨_,rfl⟩; simp),
    fun z => by by_cases y = z <;> simp [*]⟩

lemma pull {W : Type} [MeasurableSpace W] (h : Crisp f) {g : W → X} (hg : Measurable g) :
    Crisp (fun w => f (g w)) :=
  ⟨h.range.mono (by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩), fun y => hg (h.fiber y)⟩

lemma measurableSet (h : Crisp f) (q : Y → X → Prop)
    (hq : ∀ y, MeasurableSet {x | q y x}) :
    MeasurableSet {x | q (f x) x} := by
  have e : {x | q (f x) x} = ⋃ y ∈ Set.range f, {x | f x = y} ∩ {x | q y x} := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · exact fun h => ⟨_, Set.mem_range_self x, rfl, h⟩
    · rintro ⟨y,-,e,h⟩
      change f x = y at e; subst y; exact h
  rw [e]
  exact MeasurableSet.biUnion h.range fun y _ => (h.fiber y).inter (hq y)

lemma on [MeasurableSpace Z] (h : Crisp f) {r : Y → X → Z} (hr : ∀ y, Measurable (r y)) :
    Measurable (fun x => r (f x) x) :=
  fun s hs => h.measurableSet (fun y x => r y x ∈ s) (fun y => hr y hs)

lemma bind (h : Crisp f) {r : Y → X → Z} (hr : ∀ y, Crisp (r y)) :
    Crisp (fun x => r (f x) x) := by
  refine ⟨(h.range.biUnion (fun y _ => (hr y).range)).mono ?_,
    fun z => h.measurableSet (fun y x => r y x = z) (fun y => (hr y).fiber z)⟩
  rintro _ ⟨x, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨_, Set.mem_range_self x, Set.mem_range_self x⟩

lemma comp (h : Crisp f) (r : Y → Z) : Crisp (fun x => r (f x)) :=
  h.bind (r := fun y _ => r y) fun _ => const _

lemma pair (h : Crisp f) {g : X → Z} (k : Crisp g) : Crisp (fun x => (f x, g x)) :=
  h.bind (r := fun y x => (y, g x)) fun _ => k.comp _

lemma ite (h : Crisp f) {g : X → Y} (k : Crisp g) {p : X → Prop} [∀ x, Decidable (p x)]
    (hp : MeasurableSet {x | p x}) :
    Crisp (fun x => if p x then f x else g x) := by
  refine ⟨(h.range.union k.range).mono ?_, fun y => ?_⟩
  · rintro _ ⟨x, rfl⟩; dsimp only; split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  · convert (hp.inter (h.fiber y)).union (hp.compl.inter (k.fiber y)) using 1
    ext x; by_cases p x <;> simp [*]

lemma pi {ι : Type} [Finite ι] {Y : ι → Type} {f : X → ∀ i, Y i}
    (h : ∀ i, Crisp (fun x => f x i)) : Crisp f := by
  constructor
  · refine (Set.countable_univ_pi (fun i => (h i).range)).mono ?_
    rintro _ ⟨x, rfl⟩ i _
    exact ⟨x, rfl⟩
  · intro y
    convert MeasurableSet.iInter (fun i => (h i).fiber (y i)) using 1
    ext; simp [funext_iff]

end Crisp

end OAI.NumberTheory.Langlands.BlochKato.SW
