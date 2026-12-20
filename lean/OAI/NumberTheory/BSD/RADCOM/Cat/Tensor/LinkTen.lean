module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-! # Transporting tensor products and their reindexings across links -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link
open Arr Ob Cut Finset

variable {C D : Sheet} [C.Tensor] [D.Tensor]
variable {F : C.Map D} [F.Sym]
variable {ι κ ν : Type*}

@[simp, wt] theorem src_list_ten (l : List ι) (x : ι → F.Link) :
    (l.ten x).src = l.ten fun i => (x i).src := by
  induction l <;> simp [*]

@[simp, wt] theorem src_ten (s : Finset ι) (x : ι → F.Link) :
    (s.ten x).src = s.ten fun i => (x i).src :=
  src_list_ten ..

@[simp, wt] theorem tgt_list_ten (l : List ι) (x : ι → F.Link) :
    (l.ten x).tgt = l.ten fun i => (x i).tgt := by
  induction l <;> simp [*]

@[simp, wt] theorem tgt_ten (s : Finset ι) (x : ι → F.Link) :
    (s.ten x).tgt = s.ten fun i => (x i).tgt :=
  tgt_list_ten ..

variable {l k : List ι} {s : Finset ι} {x y : ι → F.Link}

theorem arr_list_ten {f : ι → C.Arr} (h : ∀ i ∈ l, f i :ₒ (x i).src ⟶ (y i).src) :
    (l.ten x).arr (l.ten y) (l.ten f) = l.ten fun i => (x i).arr (y i) (f i) := by
  induction l with
  | nil => exact arr_one F
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.ten_cons]
    rw [arr_mul _ _ _ _ h.1, ih h.2]
    rw [src_list_ten, src_list_ten]
    exact list_ten_on h.2

theorem arr_ten {f : ι → C.Arr} (h : ∀ i ∈ s, f i :ₒ (x i).src ⟶ (y i).src) :
    (s.ten x).arr (s.ten y) (s.ten f) = s.ten fun i => (x i).arr (y i) (f i) :=
  arr_list_ten (l := s.toList) (by simpa using h)

section
variable [C.Rectangle] [D.Rectangle] [F.PP] [F.Rect] {U : ι → C.Cut}

theorem cut_list_ten (h : ∀ i ∈ l, U i ≤ (x i).src.full) :
    (l.ten x).cut (l.ten U) = l.ten fun i => (x i).cut (U i) := by
  induction l with
  | nil => exact cut_one
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.ten_cons]
    rw [cut_mul _ _ h.1, ih h.2]
    rw [src_list_ten]
    exact list_ten_le_full h.2

theorem cut_ten (h : ∀ i ∈ s, U i ≤ (x i).src.full) :
    (s.ten x).cut (s.ten U) = s.ten fun i => (x i).cut (U i) :=
  cut_list_ten (l := s.toList) (by simpa using h)

end

variable (x y)

theorem arr_route {f : C.Arr} (r : Route (fun i => (x i).src) l k f) :
    Route (fun i => (x i).tgt) l k ((l.ten x).arr (k.ten x) f) := by
  induction r with
  | id =>
    rwₒ [arr_id_of, tgt_list_ten]
    exact .id _

  | swap =>
    rwₒ [List.ten_append, List.ten_append, arr_swap_of, tgt_list_ten, tgt_list_ten]
    exact .swap ..
  | mul r s h g =>
    have := r.on
    have := s.on
    rwₒ [List.ten_append, List.ten_append, arr_mul]
    exact h.mul g
  | @comp _ m _ _ _ r s h g =>
    have := r.on
    have := s.on
    rwₒ [arr_comp _ (m.ten x)]
    exact h.comp g

theorem arr_weave (p : l.Perm k) (nd : l.Nodup) :
    (l.ten x).arr (k.ten x) (weave (fun i => (x i).src) l k) =
      weave (fun i => (x i).tgt) l k :=
  ((arr_route x (route_weave _ p nd)).weave_eq nd).symm

theorem arr_interchange (a b c d : F.Link) :
    (a*b*(c*d)).arr (a*c*(b*d)) (interchange a.src b.src c.src d.src) =
      interchange a.tgt b.tgt c.tgt d.tgt := by
  rw [← mul_assoc, mul_assoc a, ← mul_assoc (a*c), mul_assoc a c]
  unfold interchange
  rwₒ [arr_mul, arr_mul, arr_id, arr_id, arr_swap]

theorem arr_unzipWord (l : List ι) :
    (l.ten fun i => x i * y i).arr (l.ten x * l.ten y)
      (unzipWord l (fun i => (x i).src) (fun i => (y i).src)) =
      unzipWord l (fun i => (x i).tgt) (fun i => (y i).tgt) := by
  induction l with
  | nil => simp [arr_one]
  | cons i l ih =>
    simp only [List.ten_cons, unzipWord_cons]
    have h := arr_interchange (x i) (y i) (l.ten x) (l.ten y)
    simp only [src_list_ten, tgt_list_ten] at h
    rw [arr_comp _ (x i * y i * (l.ten x * l.ten y)), h, arr_mul,
      arr_id_of, ih, tgt_mul] <;> simp

theorem arr_unzipTen (s : Finset ι) :
    (s.ten fun i => x i * y i).arr (s.ten x * s.ten y)
      (unzipTen s (fun i => (x i).src) (fun i => (y i).src)) =
      unzipTen s (fun i => (x i).tgt) (fun i => (y i).tgt) :=
  arr_unzipWord ..

variable [Fintype ι] [Fintype κ] [Fintype ν] {τ : κ → Type*} [∀ i, Fintype (τ i)]

theorem arr_reTen (e : κ ≃ ι) :
    (univ.ten x).arr
      (univ.ten (fun i => x (e i)))
      (reTen (fun i => (x i).src) e) = reTen (fun i => (x i).tgt) e := by
  simpa [reTen] using arr_weave x (perm_reTen e) (nodup_toList _)

theorem arr_splitTen (e : κ ⊕ ν ≃ ι) :
    (univ.ten x).arr
      (univ.ten (fun i => x (e (.inl i))) * univ.ten (fun j => x (e (.inr j))))
      (splitTen (fun i => (x i).src) e) = splitTen (fun i => (x i).tgt) e := by
  simpa [splitTen] using arr_weave x (perm_splitTen e) (nodup_toList _)

theorem arr_groupTen (e : κ × ν ≃ ι) :
    (univ.ten x).arr
      (univ.ten (fun i => univ.ten (fun j => x (e (i,j)))))
      (groupTen (fun i => (x i).src) e) = groupTen (fun i => (x i).tgt) e := by
  simpa [groupTen] using arr_weave x (perm_groupTen e) (nodup_toList _)

theorem arr_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    (univ.ten x).arr
      (univ.ten (fun i => univ.ten (fun j => x (e ⟨i,j⟩))))
      (groupTen' (fun i => (x i).src) e) = groupTen' (fun i => (x i).tgt) e := by
  simpa [groupTen'] using arr_weave x (perm_groupTen' e) (nodup_toList _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Link

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Arr Ob Cut Finset

variable {C D : Sheet} [C.Tensor] [D.Tensor]
variable (F : C.Map D) [F.Sym]
variable {ι κ ν : Type*} {l k : List ι} {s : Finset ι}
variable {X Y : ι → C.Ob} {f : ι → C.Arr}

@[wt] theorem dom_list_ten (h : ∀ i ∈ l, F.Dom (X i)) : F.Dom (l.ten X) := by
  induction l with
  | nil => exact F.dom_one
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.ten_cons]
    exact F.dom_mul h.1 (ih h.2)

@[wt] theorem dom_ten (h : ∀ i ∈ s, F.Dom (X i)) : F.Dom (s.ten X) :=
  F.dom_list_ten (l := s.toList) (by simpa using h)

variable [F.StrictMul]

@[wt] theorem ob_list_ten (h : ∀ i ∈ l, F.Dom (X i)) :
    F.ob (l.ten X) = l.ten (fun i => F.ob (X i)) := by
  induction l with
  | nil => exact F.ob_one
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.ten_cons, List.ten_cons, F.ob_mul h.1 (F.dom_list_ten h.2), ih h.2]

@[wt] theorem ob_ten (h : ∀ i ∈ s, F.Dom (X i)) :
    F.ob (s.ten X) = s.ten (fun i => F.ob (X i)) :=
  F.ob_list_ten (l := s.toList) (by simpa using h)

theorem link_list_ten (h : ∀ i ∈ l, F.Dom (X i)) :
    F.link (l.ten X) = l.ten (fun i => F.link (X i)) := by
  induction l with
  | nil => exact F.link_one
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.ten_cons, List.ten_cons, F.link_mul h.1 (F.dom_list_ten h.2), ih h.2]

theorem link_ten (h : ∀ i ∈ s, F.Dom (X i)) :
    F.link (s.ten X) = s.ten (fun i => F.link (X i)) :=
  F.link_list_ten (l := s.toList) (by simpa using h)

theorem arr_list_ten (d : ∀ i ∈ l, F.Dom (f i).src) (e : ∀ i ∈ l, F.Dom (f i).tgt) :
    F.arr (l.ten f) = l.ten (fun i => F.arr (f i)) := by
  induction l with
  | nil => exact F.arr_one
  | cons i l ih =>
    rw [List.forall_mem_cons] at d e
    rw [List.ten_cons, List.ten_cons, F.arr_mul d.1 e.1, ih d.2 e.2]
    · rw [src_list_ten]; exact F.dom_list_ten d.2
    · rw [tgt_list_ten]; exact F.dom_list_ten e.2

theorem arr_ten (d : ∀ i ∈ s, F.Dom (f i).src) (e : ∀ i ∈ s, F.Dom (f i).tgt) :
    F.arr (s.ten f) = s.ten (fun i => F.arr (f i)) :=
  F.arr_list_ten (l := s.toList) (by simpa using d) (by simpa using e)

section
variable [C.Rectangle] [D.Rectangle] [F.PP] [F.Rect] {U : ι → C.Cut}

theorem cut_list_ten_of (d : ∀ i ∈ l, F.Dom (X i)) (h : ∀ i ∈ l, U i ≤ (X i).full) :
    F.cut (l.ten U) = l.ten (fun i => F.cut (U i)) := by
  induction l with
  | nil => exact F.cut_one
  | cons i l ih =>
    rw [List.forall_mem_cons] at d h
    rw [List.ten_cons, List.ten_cons,
      F.cut_mul_of d.1 (F.dom_list_ten d.2) h.1 (list_ten_le_full h.2), ih d.2 h.2]

theorem cut_ten_of (d : ∀ i ∈ s, F.Dom (X i)) (h : ∀ i ∈ s, U i ≤ (X i).full) :
    F.cut (s.ten U) = s.ten (fun i => F.cut (U i)) :=
  F.cut_list_ten_of (l := s.toList) (X := X) (by simpa using d) (by simpa using h)

theorem cut_list_ten [F.Total] (l : List ι) (U : ι → C.Cut) :
    F.cut (l.ten U) = l.ten (fun i => F.cut (U i)) := by
  induction l with
  | nil => exact F.cut_one
  | cons i l ih => rw [List.ten_cons, List.ten_cons, F.cut_mul, ih]

theorem cut_ten [F.Total] (s : Finset ι) (U : ι → C.Cut) :
    F.cut (s.ten U) = s.ten (fun i => F.cut (U i)) :=
  F.cut_list_ten ..

end

theorem arr_route {a : C.Arr} (r : Route X l k a) (d : ∀ i ∈ l, F.Dom (X i)) :
    Route (fun i => F.ob (X i)) l k (F.arr a) := by
  have e : ∀ i ∈ k, F.Dom (X i) := fun i hi => d i (r.perm.mem_iff.mpr hi)
  rw [← F.link_arr r.on (F.dom_list_ten d) (F.dom_list_ten e),
      F.link_list_ten d, F.link_list_ten e]
  have u := Link.arr_route (fun i => F.link (X i)) (r.congr fun i hi => (F.src_link (d i hi)).symm)
  exact u.congr (fun i hi => F.tgt_link (d i hi))

theorem arr_weave (p : l.Perm k) (nd : l.Nodup) (d : ∀ i ∈ l, F.Dom (X i)) :
    F.arr (weave X l k) = weave (fun i => F.ob (X i)) l k :=
  ((F.arr_route (route_weave X p nd) d).weave_eq nd).symm

theorem arr_interchange {a b c d : C.Ob}
    (ha : F.Dom a) (hb : F.Dom b) (hc : F.Dom c) (hd : F.Dom d) :
    F.arr (interchange a b c d) = interchange (F.ob a) (F.ob b) (F.ob c) (F.ob d) := by
  rwₒ [interchange, F.arr_mul, F.arr_mul, F.arr_swap, F.arr_id, F.arr_id, interchange]

theorem arr_unzipWord (d : ∀ i ∈ l, F.Dom (X i)) (e : ∀ i ∈ l, F.Dom (Y i)) :
    F.arr (unzipWord l X Y) = unzipWord l (fun i => F.ob (X i)) (fun i => F.ob (Y i)) := by
  induction l with
  | nil => simp [arr_one]
  | cons i l ih =>
    rw [List.forall_mem_cons] at d e
    have dl := F.dom_list_ten d.2
    have el := F.dom_list_ten e.2
    have := F.dom_list_ten (fun i hi => F.dom_mul (d.2 i hi) (e.2 i hi))
    rwₒ [unzipWord_cons, unzipWord_cons, F.arr_comp, F.arr_mul, F.arr_interchange,
      F.arr_id, F.ob_mul, F.ob_list_ten d.2, F.ob_list_ten e.2, ih d.2 e.2]

theorem arr_unzipTen (d : ∀ i ∈ s, F.Dom (X i)) (e : ∀ i ∈ s, F.Dom (Y i)) :
    F.arr (unzipTen s X Y) = unzipTen s (fun i => F.ob (X i)) (fun i => F.ob (Y i)) :=
  F.arr_unzipWord (l := s.toList) (by simpa using d) (by simpa using e)

section
variable [Fintype ι] [Fintype κ] [Fintype ν] {τ : κ → Type*} [∀ i, Fintype (τ i)]

theorem arr_reTen (e : κ ≃ ι) (d : ∀ i, F.Dom (X i)) :
    F.arr (reTen X e) = reTen (fun i => F.ob (X i)) e :=
  F.arr_weave (perm_reTen e) (nodup_toList _) (fun i _ => d i)

theorem arr_splitTen (e : κ ⊕ ν ≃ ι) (d : ∀ i, F.Dom (X i)) :
    F.arr (splitTen X e) = splitTen (fun i => F.ob (X i)) e :=
  F.arr_weave (perm_splitTen e) (nodup_toList _) (fun i _ => d i)

theorem arr_groupTen (e : κ × ν ≃ ι) (d : ∀ i, F.Dom (X i)) :
    F.arr (groupTen X e) = groupTen (fun i => F.ob (X i)) e :=
  F.arr_weave (perm_groupTen e) (nodup_toList _) (fun i _ => d i)

theorem arr_groupTen' (e : (Σ i : κ, τ i) ≃ ι) (d : ∀ i, F.Dom (X i)) :
    F.arr (groupTen' X e) = groupTen' (fun i => F.ob (X i)) e :=
  F.arr_weave (perm_groupTen' e) (nodup_toList _) (fun i _ => d i)

end

variable [F.Total]

theorem ob_tenT (s : Finset ι) (X : ι → C.Ob) :
    F.ob (s.ten X) = s.ten (fun i => F.ob (X i)) :=
  F.ob_ten (fun _ _ => F.dom_all _)

theorem arr_tenT (s : Finset ι) (f : ι → C.Arr) :
    F.arr (s.ten f) = s.ten (fun i => F.arr (f i)) :=
  F.arr_ten (fun _ _ => F.dom_all _) (fun _ _ => F.dom_all _)

theorem arr_unzipTenT (s : Finset ι) (X Y : ι → C.Ob) :
    F.arr (unzipTen s X Y) = unzipTen s (fun i => F.ob (X i)) (fun i => F.ob (Y i)) :=
  F.arr_unzipTen (fun _ _ => F.dom_all _) (fun _ _ => F.dom_all _)

variable [Fintype ι] [Fintype κ] [Fintype ν] {τ : κ → Type*} [∀ i, Fintype (τ i)]

theorem arr_reTenT (X : ι → C.Ob) (e : κ ≃ ι) :
    F.arr (reTen X e) = reTen (fun i => F.ob (X i)) e :=
  F.arr_reTen e (fun _ => F.dom_all _)

theorem arr_splitTenT (X : ι → C.Ob) (e : κ ⊕ ν ≃ ι) :
    F.arr (splitTen X e) = splitTen (fun i => F.ob (X i)) e :=
  F.arr_splitTen e (fun _ => F.dom_all _)

theorem arr_groupTenT (X : ι → C.Ob) (e : κ × ν ≃ ι) :
    F.arr (groupTen X e) = groupTen (fun i => F.ob (X i)) e :=
  F.arr_groupTen e (fun _ => F.dom_all _)

theorem arr_groupTen'T (X : ι → C.Ob) (e : (Σ i : κ, τ i) ≃ ι) :
    F.arr (groupTen' X e) = groupTen' (fun i => F.ob (X i)) e :=
  F.arr_groupTen' e (fun _ => F.dom_all _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
