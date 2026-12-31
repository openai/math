module

public import OAI.MeasureTheory.Langlands.LocallyCompactPolish
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import OAI.GroupTheory.Langlands.LeftActionCosets
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Topological and measurable cosets
-/

public section

namespace OAI.MeasureTheory.Langlands

open GroupTheory.Langlands

open Topology TopologicalSpace

variable {G : Type*} [Group G] {H : Type*} [Group H]

theorem leftMk_mul_right (K : Subgroup G) (g g' : G) :
    leftMk K (g * g') = g'⁻¹ • leftMk K g := by
  rw [leftMk, mul_inv_rev]
  rfl

theorem leftMk_eq_range {i : H →* G} {a b : G} :
    leftMk i.range a = leftMk i.range b ↔ ∃ h, i h * b = a := by
  rw [leftMk_eq]
  exact ⟨by rintro ⟨h, hh⟩; exact ⟨h, by rw [hh, inv_mul_cancel_right]⟩,
    by rintro ⟨h, rfl⟩; exact ⟨h, by simp⟩⟩

@[simp]
theorem leftMk_range_mul (i : H →* G) (h : H) (g : G) :
    leftMk i.range (i h * g) = leftMk i.range g :=
  leftMk_eq_range.mpr ⟨_, rfl⟩

section
variable [TopologicalSpace G] [IsTopologicalGroup G]

@[fun_prop]
theorem continuous_leftMk (K : Subgroup G) : Continuous (leftMk K) :=
  QuotientGroup.continuous_mk.comp continuous_inv

theorem isOpenMap_leftMk (K : Subgroup G) : IsOpenMap (leftMk K) :=
  QuotientGroup.isOpenMap_coe.comp (isOpenMap_inv G)

theorem isQuotientMap_leftMk (K : Subgroup G) : IsQuotientMap (leftMk K) :=
  (isOpenMap_leftMk K).isQuotientMap (continuous_leftMk K) (leftMk_surjective K)
end

variable [MeasurableSpace G] [MeasurableInv G]

@[fun_prop]
theorem measurable_leftMk (K : Subgroup G) : Measurable (leftMk K) :=
  QuotientGroup.measurable_coe.comp measurable_inv

theorem measurable_comp_leftMk {K : Subgroup G} {X : Type*} [MeasurableSpace X]
    {f : G ⧸ K → X} : Measurable (fun g => f (leftMk K g)) ↔ Measurable f := by
  refine ⟨fun hf => QuotientGroup.measurable_from_quotient.mpr ?_,
    fun hf => hf.comp (measurable_leftMk K)⟩
  simpa only [Function.comp_def, leftMk, inv_inv] using hf.comp measurable_inv

omit [MeasurableInv G] in
lemma borelSpace_quot [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G]
    (K : Subgroup G) [IsClosed (K : Set G)] : BorelSpace (G ⧸ K) := by
  have := polishSpace_of_lc G
  infer_instance

end OAI.MeasureTheory.Langlands
