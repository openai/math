module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Tensor products of objects and arrows

Functoriality, monics/epics/isos, and apartness. See
`OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm` for typing.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C : Sheet} [C.Tensor] {ι : Type*}
  {l : List ι} {s : Finset ι}
  {X : ι → C.Ob} {Y : C.Ob} {f g : ι → C.Arr}

namespace Ob

theorem id_list_ten (l : List ι) (X : ι → C.Ob) :
    (l.ten X).id = l.ten (fun i => (X i).id) := by
  induction l <;> simp only [List.ten_nil, List.ten_cons, id_one, id_mul, *]

theorem id_ten (s : Finset ι) (X : ι → C.Ob) :
    (s.ten X).id = s.ten (fun i => (X i).id) :=
  id_list_ten s.toList X

theorem list_ten_apart (h : ∀ i ∈ l, (X i).Apart Y) :
    (l.ten X).Apart Y := by
  induction l with
  | nil => exact one_apart _
  | cons i l ih =>
    rw [List.ten_cons]
    exact (h i List.mem_cons_self).mul_left
      (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

theorem apart_list_ten (h : ∀ i ∈ l, Y.Apart (X i)) :
    Y.Apart (l.ten X) :=
  (list_ten_apart fun i hi => (h i hi).symm).symm

theorem ten_apart (h : ∀ i ∈ s, (X i).Apart Y) : (s.ten X).Apart Y :=
  list_ten_apart (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

theorem apart_ten (h : ∀ i ∈ s, Y.Apart (X i)) : Y.Apart (s.ten X) :=
  (ten_apart fun i hi => (h i hi).symm).symm

end Ob

namespace Arr

theorem list_ten_comp_list_ten (h : ∀ i ∈ l, (g i).tgt = (f i).src) :
    l.ten f ⊚ l.ten g = l.ten (fun i => f i ⊚ g i) := by
  induction l with
  | nil =>
    simp only [List.ten_nil, ← id_one]
    rwₒ [comp_id, id_one]
  | cons i l ih =>
    have h' (j) (hj : j ∈ l) := h j (List.mem_cons_of_mem _ hj)
    rw [List.ten_cons, List.ten_cons, ← comp_mul_comp (h i List.mem_cons_self),
      List.ten_cons, ih h']
    rw [tgt_list_ten, src_list_ten]
    exact List.ten_congr h'

theorem ten_comp_ten (h : ∀ i ∈ s, (g i).tgt = (f i).src) :
    s.ten f ⊚ s.ten g = s.ten (fun i => f i ⊚ g i) :=
  list_ten_comp_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

@[wt] theorem iso_list_ten (h : ∀ i ∈ l, (f i).Iso) : (l.ten f).Iso := by
  induction l with
  | nil => exact iso_one
  | cons i l ih =>
    rw [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

@[wt] theorem iso_ten (h : ∀ i ∈ s, (f i).Iso) : (s.ten f).Iso :=
  iso_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

@[wt] theorem mono_list_ten [C.Biexact] (h : ∀ i ∈ l, (f i).Mono) : (l.ten f).Mono := by
  induction l with
  | nil => exact iso_one.mono
  | cons i l ih =>
    rw [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

@[wt] theorem mono_ten [C.Biexact] (h : ∀ i ∈ s, (f i).Mono) : (s.ten f).Mono :=
  mono_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

@[wt] theorem epi_list_ten [C.RightExact] (h : ∀ i ∈ l, (f i).Epi) : (l.ten f).Epi := by
  induction l with
  | nil => exact iso_one.epi
  | cons i l ih =>
    rw [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

@[wt] theorem epi_ten [C.RightExact] (h : ∀ i ∈ s, (f i).Epi) : (s.ten f).Epi :=
  epi_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
