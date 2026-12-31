module

public import OAI.NumberTheory.Langlands.RankedGrid
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Coding an ordered measure space in a Cantor cube
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

open MeasureTheory Set

/-- Countably many measurable upper sets reflecting the order. On a standard Borel
space these give a measurable order embedding in the Cantor cube. -/
class UpperCodes (Ω : Type*) [Preorder Ω] [MeasurableSpace Ω] : Prop where
  exists_tests : ∃ f : ℕ → Set Ω, (∀ n, UpperEvent (f n)) ∧
    ∀ x y, (∀ n, x ∈ f n → y ∈ f n) → x ≤ y

namespace UpperCodes

variable {Ω Θ ι : Type*}

open Classical in
/-- Code by the membership bits. -/
def code (f : ι → Set Ω) (x : Ω) (i : ι) : Bool := if x ∈ f i then true else false

@[simp] theorem code_eq_true (f : ι → Set Ω) (x : Ω) (i : ι) :
    code f x i = true ↔ x ∈ f i := by simp [code]

theorem measurable_code [MeasurableSpace Ω] {f : ι → Set Ω} (hf : ∀ i, MeasurableSet (f i)) :
    Measurable (code f) := by
  classical
  exact measurable_pi_iff.mpr fun i => Measurable.ite (hf i) measurable_const measurable_const

section

variable [PartialOrder Ω] [MeasurableSpace Ω]
  {f : ι → Set Ω} (hf : ∀ i, UpperEvent (f i))
  (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y)

include hf hr

theorem code_le_iff (x y) : code f x ≤ code f y ↔ x ≤ y := by
  constructor
  · intro hxy
    apply hr
    intro n hx
    by_contra hy
    have := hxy n
    simp [code, hx, hy] at this
    exact (by decide : ¬ true ≤ false) this
  · intro hxy n
    by_cases hx : x ∈ f n
    · simp [code, hx, (hf n).upper hxy hx]
    · simp [code, hx]

variable [Countable ι] [StandardBorelSpace Ω]

theorem measurableEmbedding_code : MeasurableEmbedding (code f) :=
  (measurable_code fun i => (hf i).meas).measurableEmbedding
    (OrderEmbedding.ofMapLEIff _ (code_le_iff hf hr)).injective

theorem generateFrom {C : Set (Set Ω)} (hC : ∀ s ∈ C, MeasurableSet s)
    (h : ∀ i, f i ∈ C) :
    MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace Ω) := by
  have hm : Measurable[MeasurableSpace.generateFrom C] (code f) :=
    letI := MeasurableSpace.generateFrom C
    measurable_code fun i => MeasurableSpace.measurableSet_generateFrom (h i)
  exact le_antisymm (MeasurableSpace.generateFrom_le hC)
    ((measurableEmbedding_code hf hr).comap_eq.ge.trans hm.comap_le)

theorem measure_ext {C : Set (Set Ω)} (hC : ∀ s ∈ C, MeasurableSet s)
    (h : ∀ i, f i ∈ C) (hπ : IsPiSystem C) (hu : univ ∈ C)
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ s ∈ C, μ.real s = ν.real s) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    (generateFrom hf hr hC h).symm hπ (iUnion_const _) (fun _ => hu) (fun _ => measure_ne_top _ _)
    (fun s hs => ?_)
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν), he s hs]

end

variable [Countable ι]

theorem exists_code (Ω : Type*) [PartialOrder Ω] [MeasurableSpace Ω] [UpperCodes Ω]
    [StandardBorelSpace Ω] :
    ∃ e : Ω ↪o (ℕ → Bool), MeasurableEmbedding e := by
  obtain ⟨f, hf, h⟩ := exists_tests (Ω := Ω)
  exact ⟨OrderEmbedding.ofMapLEIff _ (code_le_iff hf h), measurableEmbedding_code hf h⟩


variable [Preorder Ω] [MeasurableSpace Ω] [Preorder Θ] [MeasurableSpace Θ]

theorem of_tests (f : ι → Set Ω) (hf : ∀ i, UpperEvent (f i))
    (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y) :
    UpperCodes Ω := by
  constructor
  cases isEmpty_or_nonempty ι
  · exact ⟨fun _ => ∅, fun _ => .empty, fun _ _ _ => hr _ _ (by simp)⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  refine ⟨fun n => f (g n), fun n => hf _, fun x y h => hr x y ?_⟩
  intro i
  obtain ⟨n, rfl⟩ := hg i
  exact h n

instance : UpperCodes ℝ := by
  apply of_tests (fun q : ℚ => Ici (q : ℝ)) (fun q => ⟨measurableSet_Ici, isUpperSet_Ici _⟩)
  intro x y h
  by_contra! hxy
  obtain ⟨q, hy, hx⟩ := exists_rat_btwn hxy
  exact hy.not_ge (h q hx.le)

instance [UpperCodes Ω] [UpperCodes Θ] : UpperCodes (Ω × Θ) := by
  obtain ⟨f, hf, hf'⟩ := exists_tests (Ω := Ω)
  obtain ⟨g, hg, hg'⟩ := exists_tests (Ω := Θ)
  refine of_tests (Sum.elim (fun i => Prod.fst ⁻¹' f i) (fun j => Prod.snd ⁻¹' g j)) ?_ ?_
  · rintro (i|j)
    · exact (hf i).fst
    · exact (hg j).snd
  · exact fun _ _ h => ⟨hf' _ _ (fun i => h (.inl i)), hg' _ _ (fun j => h (.inr j))⟩


instance {X : ι → Type*} [∀ i, Preorder (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, UpperCodes (X i)] : UpperCodes (∀ i, X i) := by
  choose f hf hr using fun i => exists_tests (Ω := X i)
  apply of_tests (fun p : ι × ℕ => (fun x => x p.1) ⁻¹' (f p.1 p.2))
  · exact fun p => (hf _ _).preimage (measurable_pi_apply _) (fun _ _ h => h _)
  · exact fun _ _ h i => hr i _ _ (fun n => h (i, n))

theorem of_countable [Countable Ω] [MeasurableSingletonClass Ω] : UpperCodes Ω :=
  of_tests Ici (fun _ => ⟨(Set.to_countable _).measurableSet, isUpperSet_Ici _⟩)
    (fun x _ h => h x self_mem_Ici)

end UpperCodes

namespace UpperCodes

variable {Ω Θ : Type*}
  [PartialOrder Ω] [MeasurableSpace Ω] [StandardBorelSpace Ω] [UpperCodes Ω]
  [PartialOrder Θ] [MeasurableSpace Θ] [StandardBorelSpace Θ] [UpperCodes Θ]

theorem measure_ext_upper {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ s, UpperEvent s → μ.real s = ν.real s) : μ = ν := by
  obtain ⟨f, hf, hr⟩ := exists_tests (Ω := Ω)
  exact measure_ext hf hr (C := {s | UpperEvent s}) (fun _ h => h.meas) hf
    (fun _ hs _ ht _ => hs.inter ht) .univ he

theorem measure_ext_prod {μ ν : Measure (Ω × Θ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ s t, UpperEvent s → UpperEvent t → μ.real (s ×ˢ t) = ν.real (s ×ˢ t)) :
    μ = ν := by
  obtain ⟨f, hf, hr⟩ := exists_tests (Ω := Ω)
  obtain ⟨g, hg, hr'⟩ := exists_tests (Ω := Θ)
  let h : ℕ ⊕ ℕ → Set (Ω × Θ) :=
    Sum.elim (fun i => f i ×ˢ univ) (fun j => univ ×ˢ g j)
  let C := {u : Set (Ω × Θ) | ∃ s t, UpperEvent s ∧ UpperEvent t ∧ s ×ˢ t = u}
  have hu : ∀ u ∈ C, UpperEvent u := by
    rintro _ ⟨s, t, hs, ht, rfl⟩
    exact hs.prod ht
  have hh (i) : h i ∈ C := by
    cases i
    · exact ⟨_, _, hf _, .univ, rfl⟩
    · exact ⟨_, _, .univ, hg _, rfl⟩
  refine measure_ext (fun i => hu _ (hh i)) ?_ (fun u h => (hu u h).meas) hh ?_
    ⟨_, _, .univ, .univ, univ_prod_univ⟩ ?_
  · exact fun _ _ l =>
      ⟨hr _ _ fun i e => (l (.inl i) ⟨e, trivial⟩).1, hr' _ _ fun j e => (l (.inr j) ⟨trivial, e⟩).2⟩
  · rintro _ ⟨s, t, hs, ht, rfl⟩ _ ⟨s', t', hs', ht', rfl⟩ _
    exact ⟨_, _, hs.inter hs', ht.inter ht', (prod_inter_prod ..).symm⟩
  · rintro _ ⟨s, t, hs, ht, rfl⟩
    exact he _ _ hs ht

end OAI.Combinatorics.Langlands.UpperCodes
