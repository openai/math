module

public import OAI.AlgebraicGeometry.Langlands.CFF.Div

/-! # Evaluation of a function at a place with pole value -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

variable {x : F} (w : Place k F)

open Classical in
/-- Specialization, `none` for a pole. -/
def value (x : F) : Option k :=
  if h : x ∈ w.ring then some (w.residue ⟨x,h⟩) else none

theorem value_of_mem (h : x ∈ w.ring) :
    w.value x = some (w.residue ⟨x,h⟩) := dite_eq_left h

theorem value_none : w.value x = none ↔ x ∉ w.ring := by
  by_cases h : x ∈ w.ring <;> simp [value, h]

theorem value_none_ord : w.value x = none ↔ 0 < w.ord x⁻¹ := by
  simp [w.value_none, w.mem]

theorem value_some (a : k) : w.value x = some a ↔ w.Has (x - algebraMap k F a) 1 := by
  by_cases h : x ∈ w.ring
  · rw [w.value_of_mem h, Option.some.injEq]
    exact w.residue_eq _ _
  · rw [w.value_none.mpr h]
    refine iff_of_false (by simp) (fun he => h ?_)
    simpa using add_mem (w.has_zero.mp (he.mono (by decide))) (w.ring.algebraMap_mem a)

theorem value_some_ord (a : k) (hx : Transcendental k x) :
    w.value x = some a ↔ 0 < w.ord (x - algebraMap k F a) := by
  have hn : x - algebraMap k F a ≠ 0 := sub_ne_zero.mpr fun h =>
    hx (h.symm ▸ isAlgebraic_algebraMap _)
  rw [w.value_some, Has, or_iff_right hn]
  omega

theorem finite_value (hx : Transcendental k x) (a : Option k) :
    {w : Place k F | w.value x = a}.Finite := by
  cases a with
  | none => simp only [value_none_ord]; exact finite_zeros _ _
  | some c => simp only [value_some_ord _ _ hx]; exact finite_zeros _ _

omit [Curve k F] in
theorem exists_pole (hx : Transcendental k x) : ∃ w : Place k F, x ∉ w.ring := by
  by_contra! h
  obtain ⟨_,rfl⟩ := const_of_regular h
  exact hx (isAlgebraic_algebraMap _)

theorem surjective_value (hx : Transcendental k x) :
    Function.Surjective (fun w : Place k F => w.value x) := by
  rintro (_ | a)
  · obtain ⟨w,h⟩ := exists_pole hx
    exact ⟨w, w.value_none.mpr h⟩
  · have h : Transcendental k (x - algebraMap k F a)⁻¹ := fun he => hx (by
      simpa using he.inv.add (isAlgebraic_algebraMap a))
    obtain ⟨w,hw⟩ := exists_pole h
    exact ⟨w, (w.value_some_ord _ hx).mpr (by simpa [w.mem] using hw)⟩

instance : Infinite (Place k F) :=
  let ⟨_,h,_⟩ := Curve.exists_gen (k := k) (F := F)
  Infinite.of_surjective _ (surjective_value h)

instance [Countable k] : Countable (Place k F) := by
  obtain ⟨x,h,_⟩ := Curve.exists_gen (k := k) (F := F)
  exact countable_univ_iff.mp ((countable_iUnion fun a => (finite_value h a).countable).mono
    fun w _ => mem_iUnion.mpr ⟨w.value x,rfl⟩)

end OAI.AlgebraicGeometry.Langlands.CFF.Place
