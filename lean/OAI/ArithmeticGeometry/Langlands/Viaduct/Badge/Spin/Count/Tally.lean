module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Linarith

/-!
# Score of a patch
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped symmDiff
open MeasureTheory Function

namespace Spin

section
open Set

variable {Ω I : Type} [MeasurableSpace Ω] {v : Measure Ω} [IsProbabilityMeasure v]
variable [Fintype I]

/-- Compare exact disjoint pieces with approximants. -/
structure Count (v : Measure Ω) (D X : I → Set Ω) (a : ℝ) : Prop where
  disj : Pairwise fun i j => Disjoint (D i) (D j)
  meas (i) : MeasurableSet (D i)
  rest : v.real (⋃ i, D i)ᶜ < a
  err : ∑ i, v.real (X i ∆ D i) ≤ a

namespace Count

variable {D X : I → Set Ω} {a : ℝ}

lemma budget (h : Count v D X a) : ∑ i, v.real (X i) ≤ 1 + a := by
  refine le_trans ?_ (add_le_add (measureReal_le_one (μ := v) (s := ⋃ i, D i)) h.err)
  rw [measureReal_iUnion_fintype h.disj h.meas, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => le_trans (measureReal_mono ?_) (measureReal_union_le ..)
  intro z hz
  by_cases g : z ∈ D i
  · exact Or.inl g
  · exact Or.inr (Or.inl ⟨hz, g⟩)

lemma save (h : Count v D X a) {A B : Set Ω}
    (s : ∀ i, A ∩ D i ∩ X i ⊆ B) : v.real A < v.real B + 2*a := by
  have sub : A ⊆ B ∪ ((⋃ i, D i)ᶜ ∪ ⋃ i, X i ∆ D i) := by
    intro z hz
    by_cases g : z ∈ ⋃ i, D i
    · obtain ⟨i, d⟩ := mem_iUnion.mp g
      by_cases x : z ∈ X i
      · exact Or.inl (s i ⟨⟨hz, d⟩, x⟩)
      · exact Or.inr (.inr (mem_iUnion.mpr ⟨i, Or.inr ⟨d, x⟩⟩))
    · exact Or.inr (.inl g)
  rw [two_mul]
  refine ((measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_union_le ..)).trans_lt ?_
  exact add_lt_add_right ((measureReal_union_le ..).trans_lt
    (add_lt_add_of_lt_of_le h.rest ((measureReal_iUnion_fintype_le _).trans h.err))) _

lemma fill (h : Count v D X a) : 1 - 2*a < v.real (⋃ i, X i) := by
  rw [sub_lt_iff_lt_add]
  simpa using h.save (A := univ) (B := ⋃ i, X i) fun i _ hz => mem_iUnion.mpr ⟨i, hz.2⟩

lemma shifted (h : Count v D X a) (f : I → Ω → Ω)
    (pres : ∀ i, MeasurePreserving (f i) v v)
    (E : Set Ω) (me : MeasurableSet E) :
    v.real (⋃ i, f i ⁻¹' (E ∩ D i)) ≤ v.real E := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp_rw [fun i => (pres i).measureReal_preimage ((me.inter (h.meas i)).nullMeasurableSet)]
  rw [← measureReal_iUnion_fintype]
  · exact measureReal_mono (iUnion_subset fun i => inter_subset_left)
  · intro i j hij; exact (h.disj hij).mono inter_subset_right inter_subset_right
  · exact fun i => me.inter (h.meas i)

/-- Prediction P approximates A. On D i, f i preserves P. -/
lemma win (h : Count v D X a) (f : I → Ω → Ω)
    (pres : ∀ i, MeasurePreserving (f i) v v) (fix : ∀ i, f i ⁻¹' D i = D i)
    (A P : Set Ω) (stable : ∀ i z, z ∈ D i → z ∈ P → f i z ∈ P)
    (me : MeasurableSet (P ∆ A)) (err : v.real (P ∆ A) ≤ a) :
    v.real A - 4*a < v.real (⋃ i, X i ∩ A ∩ (f i ⁻¹' A)) := by
  let B := ⋃ i, X i ∩ A ∩ (f i ⁻¹' A)
  let E := P ∆ A
  let L := ⋃ i, f i ⁻¹' (E ∩ D i)
  have lost : v.real L ≤ a := (h.shifted f pres E me).trans err
  have g : v.real A < v.real (B ∪ E ∪ L) + 2*a := by
    apply h.save
    rintro i z ⟨⟨t, d⟩, x⟩
    by_cases p : z ∈ P
    · by_cases u : f i z ∈ A
      · exact Or.inl (.inl (mem_iUnion.mpr ⟨i, ⟨x, t⟩, u⟩))
      · have d' : z ∈ f i ⁻¹' D i := by rwa [fix]
        exact Or.inr (mem_iUnion.mpr ⟨i, Or.inl ⟨stable i z d p, u⟩, d'⟩)
    · exact Or.inl (.inr (.inr ⟨t, p⟩))
  change v.real E ≤ a at err
  change _ < v.real B
  linarith [measureReal_union_le (μ := v) B E, measureReal_union_le (μ := v) (B ∪ E) L]

omit [IsProbabilityMeasure v] in
lemma pre (h : Count v D X a) {f : Ω → Ω}
    (pres : MeasurePreserving f v v) (me : ∀ i, MeasurableSet (X i)) :
    Count v (fun i => f ⁻¹' D i) (fun i => f ⁻¹' X i) a where
  disj i j hij := (h.disj hij).preimage _
  meas i := pres.measurable (h.meas i)
  rest := by
    rw [← preimage_iUnion, ← preimage_compl,
      pres.measureReal_preimage ((MeasurableSet.iUnion h.meas).compl.nullMeasurableSet)]
    exact h.rest
  err := by
    simp_rw [← preimage_symmDiff, fun i =>
      pres.measureReal_preimage (((me i).symmDiff (h.meas i)).nullMeasurableSet)]
    exact h.err

end Count
end
end Spin

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
