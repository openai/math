module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange

/-!
# Pulling columns out of tensor words

`unzipWord` and `unzipTen` split the tensor of rows, taking the
tensor down each column, then the product of the columns.
We prove associativity both in rows (append) and columns (mul),
commutativity in columns, unit laws, naturality, and action on
rectangles. Compatibility with row permutation will follow later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open Arr Cut
variable {C : Sheet} [C.Tensor] {ι : Type*}

def unzipWord : List ι → (ι → C.Ob) → (ι → C.Ob) → C.Arr
  | [], _, _ => 1
  | i :: l, X, Y =>
    interchange (X i) (Y i) (l.ten X) (l.ten Y) ⊚ (X i * Y i).id * unzipWord l X Y

def unzipTen (s : Finset ι) (X Y : ι → C.Ob) : C.Arr :=
  unzipWord s.toList X Y

variable (i : ι) (l : List ι) (s : Finset ι) (X Y Z : ι → C.Ob)

@[simp] theorem unzipWord_nil : unzipWord [] X Y = 1 := unzipWord.eq_1 ..

theorem unzipWord_cons : unzipWord (i :: l) X Y =
    interchange (X i) (Y i) (l.ten X) (l.ten Y) ⊚ (X i * Y i).id * unzipWord l X Y :=
  unzipWord.eq_2 ..

@[simp] theorem unzipWord_singleton : unzipWord [i] X Y = (X i * Y i).id := by
  rwₒ [unzipWord_cons, unzipWord_nil, mul_one, List.ten_nil, List.ten_nil,
    interchange_one_right, mul_one, comp_id]

@[simp] theorem unzipWord_toList : unzipWord s.toList X Y = unzipTen s X Y := rfl

@[simp] theorem unzipTen_empty : unzipTen ∅ X Y = 1 := by simp [unzipTen]

@[simp] theorem unzipTen_singleton : unzipTen {i} X Y = (X i * Y i).id := by simp [unzipTen]

theorem unzipWord_on :
    unzipWord l X Y :ₒ l.ten (fun i => X i * Y i) ⟶ l.ten X * l.ten Y := by
  induction l with
  | nil => rw [unzipWord_nil]; wt
  | cons i l ih => rw [unzipWord_cons]; wt

@[simp, wt] theorem src_unzipWord :
    (unzipWord l X Y).src = l.ten (fun i => X i * Y i) :=
  (unzipWord_on ..).src

@[simp, wt] theorem tgt_unzipWord :
    (unzipWord l X Y).tgt = l.ten X * l.ten Y :=
  (unzipWord_on ..).tgt

@[simp, wt] theorem iso_unzipWord : (unzipWord l X Y).Iso := by
  induction l with
  | nil => rw [unzipWord_nil]; wt
  | cons i l ih => rw [unzipWord_cons]; wt

theorem unzipTen_on :
    unzipTen s X Y :ₒ s.ten (fun i => X i * Y i) ⟶ s.ten X * s.ten Y :=
  unzipWord_on ..

@[simp, wt] theorem src_unzipTen :
    (unzipTen s X Y).src = s.ten (fun i => X i * Y i) :=
  (unzipTen_on ..).src

@[simp, wt] theorem tgt_unzipTen :
    (unzipTen s X Y).tgt = s.ten X * s.ten Y :=
  (unzipTen_on ..).tgt

@[simp, wt] theorem iso_unzipTen : (unzipTen s X Y).Iso :=
  iso_unzipWord ..

theorem unzipWord_append (k : List ι) :
    unzipWord (l ++ k) X Y =
      interchange (l.ten X) (l.ten Y) (k.ten X) (k.ten Y) ⊚
        unzipWord l X Y * unzipWord k X Y := by
  induction l with
  | nil =>
    rwₒ [List.nil_append, unzipWord_nil, List.ten_nil, List.ten_nil,
      interchange_one_left, one_mul, one_mul, id_comp]
  | cons i l ih =>
    rw [List.cons_append, unzipWord_cons, ih, unzipWord_cons]
    simp only [List.ten_append, List.ten_cons]
    rwₒ [id_mul_comp, ← comp_assoc, ← interchange_three_rows, ← mul_assoc, comp_assoc,
      ← comp_mul_comp, id_comp]

@[simp] theorem unzipWord_one_right :
    unzipWord l X (fun _ => 1) = (l.ten X).id := by
  induction l with
  | nil => simp [id_one]
  | cons i l ih =>
    rwₒ [unzipWord_cons, ih, interchange_one_left, List.ten_one,
      mul_one, mul_one, id_comp, List.ten_cons, id_mul]

@[simp] theorem unzipWord_one_left :
    unzipWord l (fun _ => 1) X = (l.ten X).id := by
  induction l with
  | nil => simp [id_one]
  | cons i l ih =>
    rwₒ [unzipWord_cons, ih, List.ten_one, interchange_one_right,
      one_mul, id_comp, List.ten_cons, id_mul]

@[simp] theorem unzipTen_one_right :
    unzipTen s X (fun _ => 1) = (s.ten X).id :=
  unzipWord_one_right ..

@[simp] theorem unzipTen_one_left :
    unzipTen s (fun _ => 1) X = (s.ten X).id :=
  unzipWord_one_left ..

theorem unzipWord_swap :
    (l.ten X).swap (l.ten Y) ⊚ unzipWord l X Y =
      unzipWord l Y X ⊚ l.ten (fun i => (X i).swap (Y i)) := by
  induction l with
  | nil => simp [id_one]
  | cons i l ih =>
    rw [unzipWord_cons, unzipWord_cons]
    simp only [List.ten_cons]
    rw [← comp_assoc, interchange_swap_cols, comp_assoc, ← comp_mul_comp, comp_id,
      ih, comp_assoc, ← comp_mul_comp, id_comp] <;> simp

theorem unzipTen_swap :
    (s.ten X).swap (s.ten Y) ⊚ unzipTen s X Y =
      unzipTen s Y X ⊚ s.ten (fun i => (X i).swap (Y i)) :=
  unzipWord_swap ..

theorem unzipWord_nat (f g : ι → C.Arr) :
    unzipWord l (fun i => (f i).tgt) (fun i => (g i).tgt) ⊚ l.ten (fun i => f i * g i) =
      l.ten f * l.ten g ⊚ unzipWord l (fun i => (f i).src) (fun i => (g i).src) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [unzipWord_cons, unzipWord_cons]
    simp only [List.ten_cons]
    rw [comp_assoc, ← comp_mul_comp, id_comp, ih, ← comp_assoc]
    all_goals try solve | simp
    have h := interchange_nat (f i) (g i) (l.ten f) (l.ten g)
    simp only [src_list_ten, tgt_list_ten] at h
    rwₒ [← h, comp_assoc, ← comp_mul_comp, comp_id]

variable {X Y} in
theorem unzipWord_congr {l : List ι} {X' Y' : ι → C.Ob}
    (hx : ∀ i ∈ l, X i = X' i) (hy : ∀ i ∈ l, Y i = Y' i) :
    unzipWord l X Y = unzipWord l X' Y' := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at hx hy
    rw [unzipWord_cons, unzipWord_cons, hx.1, hy.1, ih hx.2 hy.2,
      List.ten_congr hx.2, List.ten_congr hy.2]

variable {X Y} in
theorem unzipTen_congr {s : Finset ι} {X' Y' : ι → C.Ob}
    (hx : ∀ i ∈ s, X i = X' i) (hy : ∀ i ∈ s, Y i = Y' i) :
    unzipTen s X Y = unzipTen s X' Y' :=
  unzipWord_congr (l := s.toList) (by simpa using hx) (by simpa using hy)

variable {X Y} in
theorem unzipWord_nat_on {l : List ι} {X' Y' : ι → C.Ob} {f g : ι → C.Arr}
    (hf : ∀ i ∈ l, f i :ₒ X i ⟶ X' i) (hg : ∀ i ∈ l, g i :ₒ Y i ⟶ Y' i) :
    unzipWord l X' Y' ⊚ l.ten (fun i => f i * g i) =
      l.ten f * l.ten g ⊚ unzipWord l X Y := by
  have h := unzipWord_nat l f g
  rwa [unzipWord_congr (fun i hi => (hf i hi).src) (fun i hi => (hg i hi).src),
      unzipWord_congr (fun i hi => (hf i hi).tgt) (fun i hi => (hg i hi).tgt)] at h

theorem unzipTen_nat (f g : ι → C.Arr) :
    unzipTen s (fun i => (f i).tgt) (fun i => (g i).tgt) ⊚ s.ten (fun i => f i * g i) =
      s.ten f * s.ten g ⊚ unzipTen s (fun i => (f i).src) (fun i => (g i).src) :=
  unzipWord_nat ..

variable {X Y} in
theorem unzipTen_nat_on {s : Finset ι} {X' Y' : ι → C.Ob} {f g : ι → C.Arr}
    (hf : ∀ i ∈ s, f i :ₒ X i ⟶ X' i) (hg : ∀ i ∈ s, g i :ₒ Y i ⟶ Y' i) :
    unzipTen s X' Y' ⊚ s.ten (fun i => f i * g i) =
      s.ten f * s.ten g ⊚ unzipTen s X Y :=
  unzipWord_nat_on (l := s.toList) (by simpa using hf) (by simpa using hg)

@[simp] theorem unzipWord_map {κ : Type*} (l : List κ) (f : κ → ι) :
    unzipWord (l.map f) X Y = unzipWord l (fun j => X (f j)) (fun j => Y (f j)) := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, unzipWord_cons, unzipWord_cons, ih,
      List.ten_map, List.ten_map]

theorem unzipWord_flatMap {κ : Type*} (l : List κ) (f : κ → List ι) :
    unzipWord (l.flatMap f) X Y =
      unzipWord l (fun j => (f j).ten X) (fun j => (f j).ten Y) ⊚
        l.ten (fun j => unzipWord (f j) X Y) := by

  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, unzipWord_append, ih, unzipWord_cons, List.ten_flatMap,
      List.ten_flatMap, List.ten_cons, comp_assoc, ← comp_mul_comp, id_comp] <;> simp

theorem unzipWord_assoc :
    unzipWord l X Y * (l.ten Z).id ⊚ unzipWord l (fun i => X i * Y i) Z =
      (l.ten X).id * unzipWord l Y Z ⊚ unzipWord l X (fun i => Y i * Z i) := by
  induction l with
  | nil => simp [id_one]
  | cons i l ih =>
    simp only [unzipWord_cons, List.ten_cons]
    have h₁ := interchange_nat (X i * Y i).id (Z i).id (unzipWord l X Y) (l.ten Z).id
    have h₂ := interchange_nat (X i).id (Y i * Z i).id (l.ten X).id (unzipWord l Y Z)
    simp only [src_id, tgt_id, src_unzipWord, tgt_unzipWord, ← id_mul] at h₁ h₂
    rwₒ [comp_mul_id, id_mul_comp]
    -- move tail unzips across the second interchange
    simp only [comp_assoc]
    rwₒ [← comp_assoc ((X i * Y i).id * _ * _), ← h₁, comp_assoc,
      ← comp_assoc ((X i * l.ten X).id * ((Y i * Z i).id * _)), ← h₂, comp_assoc]
    rwₒ [← comp_assoc, interchange_three_cols, comp_assoc]
    rwₒ [← id_mul_comp, ← id_mul_comp, ih, mul_assoc (X i)]

theorem unzipTen_assoc :
    unzipTen s X Y * (s.ten Z).id ⊚ unzipTen s (fun i => X i * Y i) Z =
      (s.ten X).id * unzipTen s Y Z ⊚ unzipTen s X (fun i => Y i * Z i) :=
  unzipWord_assoc ..

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Cut Ob
variable {C : Sheet} [C.Tensor] [C.Rectangle] {ι : Type*}
variable {l : List ι} {s : Finset ι} {X Y : ι → C.Ob} {U V : ι → C.Cut}

@[wt] theorem Cut.list_ten_le_full (h : ∀ i ∈ l, U i ≤ (X i).full) :
    l.ten U ≤ (l.ten X).full := by
  induction l with
  | nil => wt
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.ten_cons, List.ten_cons]
    exact mul_le_full h.1 (ih h.2)

@[wt] theorem Cut.ten_le_full (h : ∀ i ∈ s, U i ≤ (X i).full) :
    s.ten U ≤ (s.ten X).full :=
  list_ten_le_full (l := s.toList) (by simpa using h)

namespace Ob

theorem map_unzipWord (hu : ∀ i ∈ l, U i ≤ (X i).full) (hv : ∀ i ∈ l, V i ≤ (Y i).full) :
    (unzipWord l X Y).map (l.ten fun i => U i * V i) = l.ten U * l.ten V := by
  induction l with
  | nil =>
    rw [unzipWord_nil, ← id_one, map_id, inf_of_le_left (by wt)]
    simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at hu hv
    rw [unzipWord_cons]
    simp only [List.ten_cons]
    rw [map_comp, map_id_mul (mul_le_full hu.1 hv.1), ih hu.2 hv.2,
      map_interchange hu.1 hv.1 (list_ten_le_full hu.2) (list_ten_le_full hv.2)]
    rw [src_unzipWord]
    exact list_ten_le_full (fun i hi => mul_le_full (hu.2 i hi) (hv.2 i hi))

theorem comap_unzipWord (hu : ∀ i ∈ l, U i ≤ (X i).full) (hv : ∀ i ∈ l, V i ≤ (Y i).full) :
    (unzipWord l X Y).comap (l.ten U * l.ten V) = l.ten fun i => U i * V i := by
  rw [← map_unzipWord hu hv, (iso_unzipWord ..).mono.comap_map]
  rw [src_unzipWord]
  exact list_ten_le_full (fun i hi => mul_le_full (hu i hi) (hv i hi))

theorem map_unzipTen (hu : ∀ i ∈ s, U i ≤ (X i).full) (hv : ∀ i ∈ s, V i ≤ (Y i).full) :
    (unzipTen s X Y).map (s.ten fun i => U i * V i) = s.ten U * s.ten V :=
  map_unzipWord (l := s.toList) (by simpa using hu) (by simpa using hv)

theorem comap_unzipTen (hu : ∀ i ∈ s, U i ≤ (X i).full) (hv : ∀ i ∈ s, V i ≤ (Y i).full) :
    (unzipTen s X Y).comap (s.ten U * s.ten V) = s.ten fun i => U i * V i :=
  comap_unzipWord (l := s.toList) (by simpa using hu) (by simpa using hv)

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
