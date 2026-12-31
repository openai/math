module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Comparing measures on punctured spaces via clopen cylinders
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open MeasureTheory MeasurableSpace Set Topology

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [m : MeasurableSpace X] [BorelSpace X]

omit m [BorelSpace X] in
private lemma countable_sep {C : Set (Set X)} (hc : ∀ s ∈ C, IsClopen s)
    (hs : ∀ x y, (∀ s ∈ C, x ∈ s ↔ y ∈ s) → x = y) :
    ∃ T ⊆ C, T.Countable ∧ ∀ x y, (∀ s ∈ T, x ∈ s ↔ y ∈ s) → x = y := by
  let U (s : Set X) := s ×ˢ sᶜ ∪ sᶜ ×ˢ s
  have h (s) (h : s ∈ C) : IsOpen (U s) :=
    let a := (hc s h).isOpen
    let b := (hc s h).compl.isOpen
    (a.prod b).union (b.prod a)
  obtain ⟨T,ht,hc,e⟩ := TopologicalSpace.isOpen_biUnion_countable C U h
  refine ⟨T,ht,hc,?_⟩
  intro x y hxy
  refine hs x y (fun s h => ?_)
  by_contra hn
  have : (x,y) ∈ ⋃ s ∈ C, U s := mem_iUnion₂.mpr ⟨s,h,by simp [U]; tauto⟩
  rw [← e] at this
  obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp this
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact hy ((hxy _ ht).mp hx)
  · exact hx ((hxy _ ht).mpr hy)

private lemma clopen_compare {C : Set (Set X)} (p : X)
    (hc : ∀ s ∈ C, IsClopen s) (hoff : ∀ s ∈ C, p ∉ s)
    (hp : IsPiSystem C)
    (hs : ∀ x y, (∀ s ∈ C, x ∈ s ↔ y ∈ s) → x = y)
    {μ ν : Measure X} (h : ∀ s ∈ C, μ s = ν s ∧ μ s < ⊤) :
    μ.restrict {p}ᶜ = ν.restrict {p}ᶜ := by
  obtain ⟨T,ht,htc,hts⟩ := countable_sep hc hs
  let D := insert {p} C
  have sep := @CountablySeparated.mk X (generateFrom D)
    ⟨T,htc,fun _ h => measurableSet_generateFrom (Or.inr (ht h)),fun _ _ _ _ => hts _ _⟩
  have gen : m = generateFrom D := by
    have le : generateFrom D ≤ m := generateFrom_le (by
      rintro s (rfl|h)
      · exact measurableSet_singleton _
      · exact (hc s h).isOpen.measurableSet)
    refine le_antisymm ?_ le
    intro s hs
    have emb := @Measurable.measurableEmbedding X X (generateFrom D) id sep m _
      (measurable_id'' le) Function.injective_id
    simpa using @MeasurableEmbedding.measurableSet_image' X X m (generateFrom D) id emb s hs
  have hd : IsPiSystem D := by
    rintro s (rfl|h) t (rfl|h') ⟨x,hx,hy⟩
    · rw [inter_self]; exact Or.inl rfl
    · obtain rfl := hx; exact (hoff _ h' hy).elim
    · obtain rfl := hy; exact (hoff _ h hx).elim
    · exact Or.inr (hp _ h _ h' ⟨x,hx,hy⟩)
  apply Measure.ext_of_generateFrom_of_cover_subset gen hd
    (insert_subset_insert ht) (htc.insert _)
  · rw [sUnion_insert]
    apply eq_univ_of_forall
    intro x
    by_cases hx : x = p
    · exact Or.inl hx
    right
    by_contra h
    exact hx (hts x p fun s hs => iff_of_false
      (fun hx => h ⟨s,hs,hx⟩) (hoff s (ht hs)))
  · rintro s (rfl|hs)
    · simp
    exact ((Measure.restrict_le_self s).trans_lt (h s (ht hs)).2).ne
  · rintro s (rfl|hs)
    · simp
    rw [Measure.restrict_apply (hc _ hs).isOpen.measurableSet,
      Measure.restrict_apply (hc _ hs).isOpen.measurableSet,
      inter_eq_left.mpr (subset_compl_singleton_iff.mpr (hoff s hs))]
    exact (h _ hs).1

theorem cylinder {ι : Type*} [SemilatticeSup ι] {Y : ι → Type*}
    [∀ i, Finite (Y i)] (f : ∀ i, X → Y i)
    (hc : ∀ i A, IsClopen (f i ⁻¹' A))
    (hm : ∀ {i j}, i ≤ j → ∃ g, f i = g ∘ f j)
    (hs : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (p : X) (μ ν : Measure X)
    (h : ∀ i y, y ≠ f i p →
      μ (f i ⁻¹' {y}) = ν (f i ⁻¹' {y}) ∧ μ (f i ⁻¹' {y}) < ⊤) :
    μ.restrict {p}ᶜ = ν.restrict {p}ᶜ := by
  let C := {s | ∃ i A, s = f i ⁻¹' A ∧ p ∉ s}
  apply clopen_compare (C := C) p
  · rintro _ ⟨i,A,rfl,-⟩
    exact hc _ _
  · rintro _ ⟨_,_,_,h⟩; exact h
  · rintro _ ⟨i,A,rfl,hA⟩ _ ⟨j,B,rfl,-⟩ -
    obtain ⟨g,e⟩ := hm (le_sup_left (a := i) (b := j))
    obtain ⟨g',e'⟩ := hm (le_sup_right (a := i) (b := j))
    exact ⟨i ⊔ j,g ⁻¹' A ∩ g' ⁻¹' B,by rw [e,e']; rfl, fun h => hA h.1⟩
  · intro x y hxy
    apply hs
    intro i
    have e (z) (hz : f i p ≠ f i z) : f i x = f i z ↔ f i y = f i z :=
      hxy _ ⟨i,{f i z},rfl,hz⟩
    by_cases hx : f i p = f i x
    · by_cases hy : f i p = f i y
      · exact hx.symm.trans hy
      exact (e y hy).mpr rfl
    exact ((e x hx).mp rfl).symm
  · rintro _ ⟨i,A,rfl,hA⟩
    let := Fintype.ofFinite A
    have he (ρ : Measure X) : ρ (f i ⁻¹' A) = ∑ y : A, ρ (f i ⁻¹' {y.val}) := by
      rw [show f i ⁻¹' A = ⋃ y ∈ A, f i ⁻¹' {y} by ext; simp,
        measure_biUnion A.to_countable
          (fun _ _ _ _ h => (disjoint_singleton.mpr h).preimage _)
          (fun _ _ => (hc _ _).isOpen.measurableSet), tsum_fintype]
    rw [he,he]
    have e (y : A) := h i y fun hy => hA (show f i p ∈ A from hy ▸ y.2)
    exact ⟨Finset.sum_congr rfl fun y _ => (e y).1,
      ENNReal.sum_lt_top.mpr (fun y _ => (e y).2)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
