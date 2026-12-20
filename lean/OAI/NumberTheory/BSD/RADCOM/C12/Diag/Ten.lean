module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Tensor products with packs

Tenfold closure of witness predicates, and permutation coherence.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Finset

universe u
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh}
variable {I : Type*} {l : List I} {s : Finset I}

omit [UPTheory] in
private lemma ten_map {A B : Type*} [Monoid A] [Monoid B] (f : A → B)
    (one : f 1 = 1) (mul : ∀ a b, f (a * b) = f a * f b) (l : List I) (a : I → A) :
    f (l.ten a) = l.ten (fun i => f (a i)) := by
  induction l <;> simp [*]

section
variable [W.Strict] [V.Strict] {F : W.Strong V} {L : Joint U V D}
variable (l s) (P : I → Pack F L)

lemma tgt_list_ten : (l.ten P).tgt = l.ten (fun i => (P i).tgt) :=
  ten_map tgt rfl (fun _ _ => rfl) _ _

lemma tgt_ten : (s.ten P).tgt = s.ten (fun i => (P i).tgt) :=
  tgt_list_ten s.toList P

lemma b_list_ten : (l.ten P).b = l.ten (fun i => (P i).b) :=
  ten_map b rfl (fun _ _ => rfl) _ _

lemma b_ten : (s.ten P).b = s.ten (fun i => (P i).b) :=
  b_list_ten s.toList P

lemma n_list_ten : (l.ten P).n = l.ten (fun i => (P i).n) :=
  ten_map n rfl (fun _ _ => rfl) _ _

lemma n_ten : (s.ten P).n = s.ten (fun i => (P i).n) :=
  n_list_ten s.toList P

lemma src_list_ten : (l.ten P).src = l.ten (fun i => (P i).src) :=
  ten_map src rfl (fun _ _ => rfl) _ _

lemma src_ten : (s.ten P).src = s.ten (fun i => (P i).src) :=
  src_list_ten s.toList P

lemma g_list_ten : (l.ten P).g = l.ten (fun i => (P i).g) :=
  ten_map g rfl (fun _ _ => rfl) _ _

lemma g_ten : (s.ten P).g = s.ten (fun i => (P i).g) :=
  g_list_ten s.toList P

end

variable [Theory.{u}] [FreeUl U] [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}

lemma base_list_ten (l : List I) (P : I → Pack F L) :
    (l.ten P).base = l.ten (fun i => (P i).base) :=
  ten_map base base_one base_mul _ _

lemma base_ten (s : Finset I) (P : I → Pack F L) :
    (s.ten P).base = s.ten (fun i => (P i).base) :=
  base_list_ten s.toList P

lemma Wit.one : (1 : Pack F L).Wit 1 := by
  simpa only [base_one, Ob.full_one] using (1 : Pack F L).wit_full

lemma Tight.one : (1 : Pack F L).Tight 1 1 := Isom.one.toTight

lemma SliceOK.one : (1 : Pack F L).SliceOK 1 := Sliced.one.ok


variable {P Q : I → Pack F L}
variable {f : I → D.G.Arr} {a : I → D.C.Arr}
variable {x : I → D.G.Cut} {c : I → D.G.Slice}

lemma Wit.list_ten (h : ∀ i ∈ l, (P i).Wit (x i)) :
    (l.ten P).Wit (l.ten x) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma Wit.ten (h : ∀ i ∈ s, (P i).Wit (x i)) :
    (s.ten P).Wit (s.ten x) :=
  Wit.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma Wit.ten_univ [Fintype I] (h : ∀ i, (P i).Wit (x i)) :
    (univ.ten P).Wit (univ.ten x) :=
  Wit.ten fun i _ => h i

lemma Same.list_ten (h : ∀ i ∈ l, (P i).Same (Q i)) :
    (l.ten P).Same (l.ten Q) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .refl _
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma Same.ten (h : ∀ i ∈ s, (P i).Same (Q i)) :
    (s.ten P).Same (s.ten Q) :=
  Same.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma Same.ten_univ [Fintype I] (h : ∀ i, (P i).Same (Q i)) :
    (univ.ten P).Same (univ.ten Q) :=
  Same.ten fun i _ => h i

lemma NL.list_ten (h : ∀ i ∈ l, (P i).NL) :
    (l.ten P).NL := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma NL.ten (h : ∀ i ∈ s, (P i).NL) :
    (s.ten P).NL :=
  NL.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma NL.ten_univ [Fintype I] (h : ∀ i, (P i).NL) :
    (univ.ten P).NL :=
  NL.ten fun i _ => h i

lemma Graph.list_ten (h : ∀ i ∈ l, (P i).Graph (Q i) (f i)) :
    (l.ten P).Graph (l.ten Q) (l.ten f) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma Graph.ten (h : ∀ i ∈ s, (P i).Graph (Q i) (f i)) :
    (s.ten P).Graph (s.ten Q) (s.ten f) :=
  Graph.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma Graph.ten_univ [Fintype I] (h : ∀ i, (P i).Graph (Q i) (f i)) :
    (univ.ten P).Graph (univ.ten Q) (univ.ten f) :=
  Graph.ten fun i _ => h i

lemma Tight.list_ten (h : ∀ i ∈ l, (P i).Tight (Q i) (f i)) :
    (l.ten P).Tight (l.ten Q) (l.ten f) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma Tight.ten (h : ∀ i ∈ s, (P i).Tight (Q i) (f i)) :
    (s.ten P).Tight (s.ten Q) (s.ten f) :=
  Tight.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma Tight.ten_univ [Fintype I] (h : ∀ i, (P i).Tight (Q i) (f i)) :
    (univ.ten P).Tight (univ.ten Q) (univ.ten f) :=
  Tight.ten fun i _ => h i

lemma Isom.list_ten (h : ∀ i ∈ l, (P i).Isom (Q i) (f i)) :
    (l.ten P).Isom (l.ten Q) (l.ten f) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma Isom.ten (h : ∀ i ∈ s, (P i).Isom (Q i) (f i)) :
    (s.ten P).Isom (s.ten Q) (s.ten f) :=
  Isom.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma Isom.ten_univ [Fintype I] (h : ∀ i, (P i).Isom (Q i) (f i)) :
    (univ.ten P).Isom (univ.ten Q) (univ.ten f) :=
  Isom.ten fun i _ => h i

lemma Arr.list_ten (h : ∀ i ∈ l, (P i).Arr (Q i) (a i)) :
    (l.ten P).Arr (l.ten Q) (l.ten a) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma Arr.ten (h : ∀ i ∈ s, (P i).Arr (Q i) (a i)) :
    (s.ten P).Arr (s.ten Q) (s.ten a) :=
  Arr.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma Arr.ten_univ [Fintype I] (h : ∀ i, (P i).Arr (Q i) (a i)) :
    (univ.ten P).Arr (univ.ten Q) (univ.ten a) :=
  Arr.ten fun i _ => h i

lemma Sliced.list_ten (h : ∀ i ∈ l, (P i).Sliced (c i) (Q i)) :
    (l.ten P).Sliced (l.ten c) (l.ten Q) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma Sliced.ten (h : ∀ i ∈ s, (P i).Sliced (c i) (Q i)) :
    (s.ten P).Sliced (s.ten c) (s.ten Q) :=
  Sliced.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma Sliced.ten_univ [Fintype I] (h : ∀ i, (P i).Sliced (c i) (Q i)) :
    (univ.ten P).Sliced (univ.ten c) (univ.ten Q) :=
  Sliced.ten fun i _ => h i

lemma SliceOK.list_ten (h : ∀ i ∈ l, (P i).SliceOK (c i)) :
    (l.ten P).SliceOK (l.ten c) := by
  induction l with
  | nil => simp only [List.ten_nil]; exact .one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i (.head _)).mul (ih fun j hj => h j (.tail _ hj))

lemma SliceOK.ten (h : ∀ i ∈ s, (P i).SliceOK (c i)) :
    (s.ten P).SliceOK (s.ten c) :=
  SliceOK.list_ten (l := s.toList) fun i hi => h i (mem_toList.mp hi)

lemma SliceOK.ten_univ [Fintype I] (h : ∀ i, (P i).SliceOK (c i)) :
    (univ.ten P).SliceOK (univ.ten c) :=
  SliceOK.ten fun i _ => h i


variable (P)

section
variable [Shifted L]

lemma Same.shift_list_ten (l : List I) (t : I → ℝ) :
    ((l.ten P).shift (l.map t).sum).Same (l.ten (fun i => (P i).shift (t i))) := by
  induction l with
  | nil =>
    simp only [List.ten_nil, List.map_nil, List.sum_nil, shift_zero]
    exact .refl _
  | cons i l ih =>
    simp only [List.ten_cons, List.map_cons, List.sum_cons]
    exact (shift_mul ..).trans (Same.mul (.refl _) ih)

lemma Same.shift_ten (s : Finset I) (t : I → ℝ) :
    ((s.ten P).shift (∑ i ∈ s, t i)).Same (s.ten (fun i => (P i).shift (t i))) := by
  simpa using Same.shift_list_ten P s.toList t
end

section

lemma Isom.route {l k : List I} {g} (h : Route (fun i => (P i).base) l k g) :
    (l.ten P).Isom (k.ten P) g := by
  induction h with
  | id l =>
    rw [← base_list_ten]
    exact Isom.id _
  | swap l k =>
    rw [List.ten_append, List.ten_append, ← base_list_ten, ← base_list_ten]
    exact Isom.swap ..
  | mul _ _ ih jh =>
    simp only [List.ten_append]
    exact ih.mul jh
  | comp _ _ ih jh =>
    exact ih.comp jh


variable {P} {X : I → D.G.Ob} (hx : ∀ i, (P i).base = X i)
include hx

lemma Isom.route_of {l k : List I} {g} (h : Route X l k g) :
    (l.ten P).Isom (k.ten P) g :=
  Isom.route P (h.congr fun i _ => (hx i).symm)

lemma Isom.weave {l k : List I} (h : l.Perm k) (hl : l.Nodup) :
    (l.ten P).Isom (k.ten P) (weave X l k) :=
  route_of hx (route_weave _ h hl)

variable [Fintype I] {J K : Type*} [Fintype J] [Fintype K]

lemma Isom.reTen (e : J ≃ I) :
    (univ.ten P).Isom (univ.ten (fun j => P (e j))) (Ob.reTen X e) := by
  simpa using route_of hx (Ob.route_reTen X e)

lemma Isom.splitTen (e : J ⊕ K ≃ I) :
    (univ.ten P).Isom
      (univ.ten (fun j => P (e (.inl j))) * univ.ten (fun k => P (e (.inr k))))
      (Ob.splitTen X e) := by
  simpa using route_of hx (Ob.route_splitTen X e)

lemma Isom.groupTen (e : J × K ≃ I) :
    (univ.ten P).Isom (univ.ten (fun j => univ.ten (fun k => P (e (j,k)))))
      (Ob.groupTen X e) := by
  simpa using route_of hx (Ob.route_groupTen X e)

lemma Isom.groupTen' {κ : J → Type*} [∀ j, Fintype (κ j)] (e : (Σ j, κ j) ≃ I) :
    (univ.ten P).Isom (univ.ten (fun j => univ.ten (fun k => P (e ⟨j,k⟩))))
      (Ob.groupTen' X e) := by
  simpa using route_of hx (Ob.route_groupTen' X e)

end
end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
