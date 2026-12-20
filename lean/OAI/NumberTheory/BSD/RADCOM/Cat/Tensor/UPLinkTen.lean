module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

/-! # Transporting tensors of arbitrary arity across ultraproduct links -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

open Ob Finset

variable {I : Type*} [Small.{1} I] [UPTheory] {U : Ultrafilter I}
variable {C : I → Sheet} [∀ i, (C i).Length] [∀ i, (C i).Reg]
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable {D : Sheet} [D.Tensor] {F : (UP U C).Map D} [F.Sym]
variable {ι κ ν : Type*}

@[simp, wt] theorem src_list_ten (l : List ι) (x : ι → F.UPLink) :
    (l.ten x).src = fun i => l.ten fun j => (x j).src i := by
  induction l <;> simp [*]

@[simp, wt] theorem src_ten (s : Finset ι) (x : ι → F.UPLink) :
    (s.ten x).src = fun i => s.ten fun j => (x j).src i :=
  src_list_ten ..

@[simp, wt] theorem tgt_list_ten (l : List ι) (x : ι → F.UPLink) :
    (l.ten x).tgt = l.ten fun j => (x j).tgt := by
  induction l <;> simp [*]

@[simp, wt] theorem tgt_ten (s : Finset ι) (x : ι → F.UPLink) :
    (s.ten x).tgt = s.ten fun j => (x j).tgt :=
  tgt_list_ten ..

@[simp] theorem toLink_list_ten (l : List ι) (x : ι → F.UPLink) :
    (l.ten x).toLink = l.ten fun j => (x j).toLink := by
  induction l <;> simp [*]

@[simp] theorem toLink_ten (s : Finset ι) (x : ι → F.UPLink) :
    (s.ten x).toLink = s.ten fun j => (x j).toLink :=
  toLink_list_ten ..

variable {l k : List ι} {s : Finset ι} {x y : ι → F.UPLink}
variable {f : ∀ i, ι → (C i).Arr} {a : ι → D.Arr}

theorem Arr.list_ten (h : ∀ j ∈ l, (x j).Arr (y j) (fun i => f i j) (a j)) :
    (l.ten x).Arr (l.ten y) (fun i => l.ten (f i)) (l.ten a) := by
  induction l with
  | nil => exact Arr.one
  | cons j l ih =>
    rw [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)

theorem Arr.ten (h : ∀ j ∈ s, (x j).Arr (y j) (fun i => f i j) (a j)) :
    (s.ten x).Arr (s.ten y) (fun i => s.ten (f i)) (s.ten a) :=
  Arr.list_ten (l := s.toList) (by simpa using h)

section
variable [D.Rectangle] [F.PP] [F.Rect] {A : ∀ i, ι → (C i).Cut} {B : ι → D.Cut}

theorem Cut.list_ten (h : ∀ j ∈ l, (x j).Cut (fun i => A i j) (B j)) :
    (l.ten x).Cut (fun i => l.ten (A i)) (l.ten B) := by
  induction l with
  | nil => exact Cut.one
  | cons j l ih =>
    rw [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)

theorem Cut.ten (h : ∀ j ∈ s, (x j).Cut (fun i => A i j) (B j)) :
    (s.ten x).Cut (fun i => s.ten (A i)) (s.ten B) :=
  Cut.list_ten (l := s.toList) (by simpa using h)

end

variable (x y)

theorem exists_arr_route {b : D.Arr} (r : Route (fun j => (x j).tgt) l k b) :
    ∃ f, (l.ten x).Arr (k.ten x) f b ∧
      ∀ i, Route (fun j => (x j).src i) l k (f i) := by
  induction r with
  | id l =>
    have h := Arr.id (l.ten x)
    rw [src_list_ten, tgt_list_ten] at h
    exact ⟨_, h, fun i => .id l⟩
  | swap l k =>
    have h := Arr.swap (l.ten x) (k.ten x)
    simp only [src_list_ten, tgt_list_ten] at h
    rw [List.ten_append, List.ten_append]
    exact ⟨_, h, fun i => .swap l k⟩
  | mul _ _ ih ik =>
    obtain ⟨f, hf, rf⟩ := ih
    obtain ⟨g, hg, rg⟩ := ik
    rw [List.ten_append, List.ten_append]
    exact ⟨_, hf.mul hg, fun i => (rf i).mul (rg i)⟩
  | comp _ _ ih ik =>
    obtain ⟨f, hf, rf⟩ := ih
    obtain ⟨g, hg, rg⟩ := ik
    exact ⟨_, hf.comp hg, fun i => (rf i).comp (rg i)⟩

theorem Arr.weave (p : l.Perm k) (nd : l.Nodup) :
    (l.ten x).Arr (k.ten x) (fun i => weave (fun j => (x j).src i) l k)
      (weave (fun j => (x j).tgt) l k) := by
  obtain ⟨f, hf, rf⟩ := exists_arr_route x (route_weave _ p nd)
  rw [funext (fun i => (rf i).weave_eq nd)]
  exact hf

theorem Arr.interchange (a b c d : F.UPLink) :
    (a*b*(c*d)).Arr (a*c*(b*d))
      (fun i => interchange (a.src i) (b.src i) (c.src i) (d.src i))
      (interchange a.tgt b.tgt c.tgt d.tgt) := by
  rw [← mul_assoc, mul_assoc a, ← mul_assoc (a*c), mul_assoc a c]
  exact ((Arr.id a).mul (Arr.swap b c)).mul (Arr.id d)

theorem Arr.unzipWord (l : List ι) :
    (l.ten fun j => x j * y j).Arr (l.ten x * l.ten y)
      (fun i => unzipWord l (fun j => (x j).src i) (fun j => (y j).src i))
      (unzipWord l (fun j => (x j).tgt) (fun j => (y j).tgt)) := by
  induction l with
  | nil =>
    simp only [List.ten_nil, mul_one, unzipWord_nil]
    exact Arr.one
  | cons j l ih =>
    have h := Arr.interchange (x j) (y j) (l.ten x) (l.ten y)
    simp only [src_list_ten, tgt_list_ten] at h
    simpa only [List.ten_cons, unzipWord_cons, src_mul, tgt_mul] using
      h.comp ((Arr.id (x j * y j)).mul ih)

theorem Arr.unzipTen (s : Finset ι) :
    (s.ten fun j => x j * y j).Arr (s.ten x * s.ten y)
      (fun i => unzipTen s (fun j => (x j).src i) (fun j => (y j).src i))
      (unzipTen s (fun j => (x j).tgt) (fun j => (y j).tgt)) :=
  Arr.unzipWord ..

variable [Fintype ι] [Fintype κ] [Fintype ν] {τ : κ → Type*} [∀ k, Fintype (τ k)]

theorem Arr.reTen (e : κ ≃ ι) :
    (univ.ten x).Arr (univ.ten fun k => x (e k))
      (fun i => reTen (fun j => (x j).src i) e)
      (reTen (fun j => (x j).tgt) e) := by
  simpa [Ob.reTen] using Arr.weave x (perm_reTen e) (nodup_toList _)

theorem Arr.splitTen (e : κ ⊕ ν ≃ ι) :
    (univ.ten x).Arr
      (univ.ten (fun k => x (e (.inl k))) * univ.ten (fun i => x (e (.inr i))))
      (fun i => splitTen (fun j => (x j).src i) e)
      (splitTen (fun j => (x j).tgt) e) := by
  simpa [Ob.splitTen] using Arr.weave x (perm_splitTen e) (nodup_toList _)

theorem Arr.groupTen (e : κ × ν ≃ ι) :
    (univ.ten x).Arr (univ.ten fun k => univ.ten fun i => x (e (k,i)))
      (fun i => groupTen (fun j => (x j).src i) e)
      (groupTen (fun j => (x j).tgt) e) := by
  simpa [Ob.groupTen] using Arr.weave x (perm_groupTen e) (nodup_toList _)

theorem Arr.groupTen' (e : (Σ k : κ, τ k) ≃ ι) :
    (univ.ten x).Arr (univ.ten fun k => univ.ten fun i => x (e ⟨k,i⟩))
      (fun i => groupTen' (fun j => (x j).src i) e)
      (groupTen' (fun j => (x j).tgt) e) := by
  simpa [Ob.groupTen'] using Arr.weave x (perm_groupTen' e) (nodup_toList _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
