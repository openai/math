module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenCut
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Rank.FMeet

/-! # Meets of cylinders in finite tensors -/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.PureRects]
         {ι : Type*} {s : Finset ι} {X : ι → C.Ob} {U V : ι → C.Cut}

theorem list_ten_inf {l : List ι}
    (hu : ∀ i ∈ l, U i ≤ (X i).full) (hv : ∀ i ∈ l, V i ≤ (X i).full) :
    l.ten U ⊓ l.ten V = l.ten (fun i => U i ⊓ V i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.forall_mem_cons] at hu hv
    rw [List.ten_cons, List.ten_cons, List.ten_cons,
        mul_inf_mul_cut hu.1 hv.1 (list_ten_le_full hu.2) (list_ten_le_full hv.2),
        ih hu.2 hv.2]

theorem ten_inf
    (hu : ∀ i ∈ s, U i ≤ (X i).full) (hv : ∀ i ∈ s, V i ≤ (X i).full) :
    s.ten U ⊓ s.ten V = s.ten (fun i => U i ⊓ V i) :=
  list_ten_inf (l := s.toList) (fun _ hi => hu _ (Finset.mem_toList.mp hi))
    (fun _ hi => hv _ (Finset.mem_toList.mp hi))

theorem fmeet_cylinders [DecidableEq ι]
    (hu : ∀ i ∈ s, U i ≤ (X i).full)
    (V : ι → C.Cut)
    (hv : ∀ i ∈ s, V i = s.ten (fun j => if i = j then U j else (X j).full)) :
    fmeet (s.ten X).full s V = s.ten U := by
  rw [fmeet_congr hv]
  suffices ∀ t, fmeet (s.ten X).full t
      (fun i => s.ten (fun j => if i = j then U j else (X j).full)) =
      s.ten (fun j => if j ∈ t then U j else (X j).full) by
    exact (this s).trans (Finset.ten_congr' fun j hj => ite_eq_left hj)
  intro t
  induction t using Finset.induction_on with
  | empty => simp [Ob.full_ten]
  | @insert i t _ ih =>
    rw [fmeet_insert, ih, ten_inf (X := X)]
    · refine Finset.ten_congr' fun j hj => ?_
      by_cases h : i = j
      · by_cases h' : j ∈ t <;> simp [h,h',hu j hj]
      · by_cases h' : j ∈ t <;> simp [h,h',Ne.symm h,hu j hj]
    · intro j hj; split
      · exact hu _ hj
      · exact le_rfl
    · intro j hj; split
      · exact hu _ hj
      · exact le_rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Cut
