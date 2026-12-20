module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet

/-!
# Tensor products of flats, cuts

See also `Cut.ten_le_full` in Tensor.Unzip.
-/

public section

variable {ι : Type*} {s : Finset ι} {l : List ι}

section

variable {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]
  {f g : ι → M}

lemma List.ten_le_ten (h : ∀ i ∈ l, f i ≤ g i) : l.ten f ≤ l.ten g := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.ten_cons, List.ten_cons]
    exact mul_le_mul' (h i List.mem_cons_self) (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

lemma Finset.ten_le_ten (h : ∀ i ∈ s, f i ≤ g i) : s.ten f ≤ s.ten g :=
  List.ten_le_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

end

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] {X : ι → C.Ob}

@[wt]
lemma Ob.flat_list_ten (h : ∀ i ∈ l, (X i).Flat) : (l.ten X).Flat := by
  induction l with
  | nil => exact flat_one
  | cons i l ih =>
    rw [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))

@[wt]
lemma Ob.flat_ten (h : ∀ i ∈ s, (X i).Flat) : (s.ten X).Flat :=
  flat_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

variable {f : ι → C.Arr}

lemma Arr.mono_list_ten_of_flat (hs : ∀ i ∈ l, (f i).src.Flat)
    (ht : ∀ i ∈ l, (f i).tgt.Flat) (hm : ∀ i ∈ l, (f i).Mono) :
    (l.ten f).Mono := by
  induction l with
  | nil => exact mono_one
  | cons i l ih =>
    simp only [List.forall_mem_cons] at hs ht hm
    have k : (l.ten f).tgt.Flat := by rw [tgt_list_ten]; exact flat_list_ten ht.2
    rw [List.ten_cons, mul_eq_comp]
    exact (k.mono_mul_id hm.1).comp (hs.1.mono_id_mul (ih hs.2 ht.2 hm.2)) (by wt)

lemma Arr.mono_ten_of_flat (hs : ∀ i ∈ s, (f i).src.Flat)
    (ht : ∀ i ∈ s, (f i).tgt.Flat) (hm : ∀ i ∈ s, (f i).Mono) : (s.ten f).Mono :=
  mono_list_ten_of_flat (l := s.toList)
    (fun _ hi => hs _ (Finset.mem_toList.mp hi)) (fun _ hi => ht _ (Finset.mem_toList.mp hi))
    (fun _ hi => hm _ (Finset.mem_toList.mp hi))

variable [C.Rectangle] {U : ι → C.Cut}

lemma Ob.full_list_ten (l : List ι) (X : ι → C.Ob) :
    (l.ten X).full = l.ten (fun i => (X i).full) := by
  induction l <;> simp only [List.ten_nil, List.ten_cons, full_one, full_mul, *]

lemma Ob.full_ten (s : Finset ι) (X : ι → C.Ob) :
    (s.ten X).full = s.ten (fun i => (X i).full) :=
  full_list_ten s.toList X

lemma Arr.map_list_ten (h : ∀ i ∈ l, U i ≤ (f i).src.full) :
    (l.ten f).map (l.ten U) = l.ten (fun i => (f i).map (U i)) := by
  induction l with
  | nil => rw [List.ten_nil, List.ten_nil, List.ten_nil, ← id_one, map_id, full_one, inf_idem]
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.ten_cons, List.ten_cons, List.ten_cons, map_mul_cut h.1, ih h.2]
    rw [src_list_ten]
    exact list_ten_le_full h.2

lemma Arr.map_ten (h : ∀ i ∈ s, U i ≤ (f i).src.full) :
    (s.ten f).map (s.ten U) = s.ten (fun i => (f i).map (U i)) :=
  map_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

end OAI.NumberTheory.BSD.RADCOM.Sheet
