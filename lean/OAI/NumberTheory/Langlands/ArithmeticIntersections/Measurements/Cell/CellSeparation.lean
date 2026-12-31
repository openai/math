module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cells
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Half-space separation for cells and their Minkowski sums. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open InnerProductSpace
namespace Cell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {c d : Cell E} {z : E} {ι : Type*}

/-- Strict separation of two disjoint cells. -/
theorem separate (h : Disjoint c d) :
    ∃ (v : E) (b : ℝ), (∀ x ∈ c, ⟪v, x⟫ < b) ∧ ∀ x ∈ d, b < ⟪v, x⟫ := by
  obtain ⟨f, b, h₁, h₂⟩ := geometric_hahn_banach_open_open
    c.convex c.isOpen d.convex d.isOpen (disjoint_coe.mpr h)
  refine ⟨(toDual ℝ E).symm f, b, ?_⟩
  simp only [toDual_symm_apply]
  exact ⟨h₁, h₂⟩

theorem separate_point (h : z ∉ closure (c : Set E)) :
    ∃ (v : E) (b : ℝ), (∀ x ∈ c, ⟪v, x⟫ < b) ∧ b < ⟪v, z⟫ := by
  obtain ⟨f, b, h₁, h₂⟩ := geometric_hahn_banach_closed_point
    c.convex.closure isClosed_closure h
  refine ⟨(toDual ℝ E).symm f, b, ?_⟩
  simp only [toDual_symm_apply]
  exact ⟨fun x hx => h₁ x (subset_closure hx), h₂⟩

theorem separate_zero (h : ¬c.IsCentral) :
    ∃ (v : E) (b : ℝ), b < 0 ∧ ∀ x ∈ c, ⟪v, x⟫ < b := by
  obtain ⟨v, b, h₁, h₂⟩ := separate_point (not_mem_closure h)
  exact ⟨v, b, by simpa using h₂, h₁⟩

section
omit [FiniteDimensional ℝ E]

private lemma sum_nonempty {s : Finset ι} {c : ι → Cell E} (hc : ∀ i ∈ s, c i ≠ ⊥) :
    (∑ i ∈ s, (c i : Set E)).Nonempty := by
  classical
  have : ∀ i ∈ s, ∃ z, z ∈ c i := fun i hi => ne_bot_iff.mp (hc i hi)
  choose! g hg using this
  exact ⟨_, (mem_finsetSum _ _ _).mpr ⟨g, fun hi => hg _ hi, rfl⟩⟩

/-- A bound on the Minkowski sum bounds the sum of suprema. -/
private lemma sum_sup {s : Finset ι} {c : ι → Cell E} (hc : ∀ i ∈ s, c i ≠ ⊥)
    {f : StrongDual ℝ E} (hf : f ≠ 0) {b : ℝ}
    (h : ∀ z ∈ ∑ i ∈ s, (c i : Set E), f z ≤ b) :
    (∀ i ∈ s, ∀ z ∈ c i, f z < sSup (f '' (c i : Set E))) ∧
      ∑ i ∈ s, sSup (f '' (c i : Set E)) ≤ b := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    constructor
    · simp
    · simpa using h 0 (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hc ⊢
    have hne : (f '' (c i : Set E)).Nonempty :=
      (show (c i : Set E).Nonempty from ne_bot_iff.mp hc.1).image f
    have bound (z) (hz : z ∈ ∑ j ∈ s, (c j : Set E)) :
        ∀ r ∈ f '' (c i : Set E), r ≤ b - f z := by
      rintro _ ⟨x, hx, rfl⟩
      rw [le_sub_iff_add_le, ← map_add]
      exact h _ (add_mem_add hx hz)
    have bound' (z) (hz : z ∈ ∑ j ∈ s, (c j : Set E)) :
        f z ≤ b - sSup (f '' (c i : Set E)) := by
      rw [le_sub_comm]
      exact csSup_le hne (bound z hz)
    obtain ⟨hlt, hle⟩ := ih hc.2 bound'
    refine ⟨⟨fun x hx => ?_, hlt⟩, le_sub_iff_add_le'.mp hle⟩
    have hopen := f.isOpenMap_of_ne_zero hf _ (c i).isOpen
    obtain ⟨r, hxr, hr⟩ := (nhdsGT_basis_Ioc_of_exists_gt (exists_gt _)).mem_iff.mp <|
      mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (mem_image_of_mem f hx))
    obtain ⟨z, hz⟩ := sum_nonempty hc.2
    exact hxr.trans_le (le_csSup ⟨_, fun _ => bound z hz _⟩ (hr ⟨hxr, le_rfl⟩))

end

/-- Separation of a cell from a Minkowski sum by a direction and a cutoff per summand.
Applies also to an empty sum. -/
theorem separate_sum {s : Finset ι} {c : ι → Cell E} (hc : ∀ i ∈ s, c i ≠ ⊥)
    (hd : d ≠ ⊥)
    (h : ∀ z : ι → E, (∀ i ∈ s, z i ∈ c i) → (∑ i ∈ s, z i) ∉ d) :
    ∃ (v : E) (b : ι → ℝ), v ≠ 0 ∧
      (∀ i ∈ s, ∀ x ∈ c i, ⟪v, x⟫ < b i) ∧ ∀ x ∈ d, ∑ i ∈ s, b i < ⟪v, x⟫ := by
  have hdj : Disjoint (d : Set E) (∑ i ∈ s, (c i : Set E)) := by
    refine Set.disjoint_right.mpr fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := (mem_finsetSum _ _ _).mp hx
    exact h z (fun _ => hz)
  obtain ⟨f, r, h₁, h₂⟩ := geometric_hahn_banach_open d.convex d.isOpen
    (convex_sum _ fun i _ => (c i).convex) hdj
  have hf : f ≠ 0 := by
    obtain ⟨x, hx⟩ := ne_bot_iff.mp hd
    obtain ⟨y, hy⟩ := sum_nonempty hc
    have := (h₁ x hx).trans_le (h₂ y hy)
    rintro rfl
    simp at this
  obtain ⟨hlt, hle⟩ := sum_sup hc (neg_ne_zero.mpr hf) (b := -r)
    (fun z hz => neg_le_neg (h₂ z hz))
  refine ⟨(toDual ℝ E).symm (-f), fun i => sSup ((-f) '' (c i : Set E)), ?_, ?_⟩
  · simpa using hf
  · simp only [toDual_symm_apply]
    exact ⟨hlt, fun x hx => hle.trans_lt (neg_lt_neg (h₁ x hx))⟩

end Cell
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
