module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Basic

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite.Hyper

variable {α β : Type}
variable {a : Hyper α} {L M : Hyper (List α)} {n : Hyper ℕ}
variable (a L M n)

@[simp] theorem nil_append : nil ++ L = L := by transfer i; simp
@[simp] theorem append_nil : L ++ nil = L := by transfer i; simp
theorem append_assoc (N : Hyper (List α)) : L ++ M ++ N = L ++ (M ++ N) := by transfer i; simp

@[simp] theorem length_nil : length (nil (α := α)) = 0 := by transfer i; simp
@[simp] theorem length_cons : (cons a L).length = L.length + 1 := by transfer i; simp
@[simp] theorem length_pureList : a.pureList.length = 1 := by transfer i; simp
@[simp] theorem length_append : (L ++ M).length = L.length + M.length := by transfer i; simp
@[simp] theorem length_imap (f : Hyper (α → β)) : (L.imap f).length = L.length := by
  transfer i; simp
@[simp] theorem length_rev : L.rev.length = L.length := by transfer i; simp
@[simp] theorem length_irange : n.irange.length = n := by transfer i; simp

theorem take_append_drop : L.take n ++ L.drop n = L := by transfer i; simp
@[simp] theorem take_zero : L.take 0 = nil := by transfer i; simp
@[simp] theorem take_length : L.take L.length = L := by transfer i; simp
@[simp] theorem drop_zero : L.drop 0 = L := by transfer i; simp
@[simp] theorem drop_length : L.drop L.length = nil := by transfer i; simp

@[simp] theorem not_mem_nil : a ∉ nil := by transfer i; simp

@[simp] theorem flatten_nil : flatten nil = nil (α := α) := by transfer i; simp
@[simp] theorem flatten_pureList : L.pureList.flatten = L := by transfer i; simp
@[simp] theorem flatten_append (U V : Hyper (List (List α))) :
    (U ++ V).flatten = U.flatten ++ V.flatten := by transfer i; simp

theorem bind_eq (f : Hyper (α → List β)) : L.bind f = (L.imap f).flatten := by transfer i; rfl

variable {a L M n}

@[simp] theorem mem_append : a ∈ L ++ M ↔ a ∈ L ∨ a ∈ M := by transfer i; simp
@[simp] theorem mem_cons {b : Hyper α} : a ∈ cons b L ↔ a = b ∨ a ∈ L := by transfer i; simp
@[simp] theorem mem_pureList {b : Hyper α} : a ∈ b.pureList ↔ a = b := by transfer i; simp
@[simp] theorem mem_imap {b : Hyper β} {f : Hyper (α → β)} :
    b ∈ L.imap f ↔ ∃ a ∈ L, f a = b := by transfer i; simp
@[simp] theorem mem_rev : a ∈ L.rev ↔ a ∈ L := by transfer i; simp
@[simp] theorem mem_irange {i : Hyper ℕ} : i ∈ n.irange ↔ i < n := by transfer i; simp
@[simp] theorem mem_flatten {U : Hyper (List (List α))} :
    a ∈ U.flatten ↔ ∃ L ∈ U, a ∈ L := by transfer i; simp
@[simp] theorem mem_bind {b : Hyper β} {f : Hyper (α → List β)} :
    b ∈ L.bind f ↔ ∃ a ∈ L, b ∈ f a := by transfer i; simp

theorem getD_mem (a) (h : n < L.length) : L.getD n a ∈ L := by
  transfer i [h]; simp [List.getD, h]

theorem get_mem [Inhabited α] (h : n < L.length) : L.get n ∈ L := getD_mem _ h

theorem get_append_inl [Inhabited α] (h : n < L.length) : (L ++ M).get n = L.get n := by
  transfer i [h]
  simp [List.getD, List.getElem?_append_left h]

theorem get_append_inr [Inhabited α] (n) : (L ++ M).get (L.length + n) = M.get n := by
  transfer i
  simp [List.getD, List.getElem?_append_right]

theorem take_succ [Inhabited α] (h : n < L.length) :
    L.take (n + 1) = L.take n ++ (L.get n).pureList := by
  transfer i [h]
  rw [List.take_succ_eq_append_getElem h]
  simp [List.getD, h]

theorem drop_eq [Inhabited α] (h : n < L.length) :
    L.drop n = (L.get n).pureList ++ L.drop (n + 1) := by
  transfer i [h]
  simp [List.getD, h]

theorem length_le_flatten {U : Hyper (List (List α))} (h : L ∈ U) :
    L.length ≤ U.flatten.length := by
  transfer i [h]
  obtain ⟨l, r, e⟩ := List.append_of_mem h
  rw [e]
  simp only [List.flatten_append, List.flatten_cons, List.length_append]
  omega

theorem get_imap_pair {γ : Type} [Inhabited β] [Inhabited γ]
    (f : Hyper (α → β)) (g : Hyper (α → γ)) (h : n < L.length) :
    ∃ a ∈ L, (L.imap f).get n = f a ∧ (L.imap g).get n = g a := by
  transfer i [h]
  exact ⟨_, List.getElem_mem h, by simp [List.getD, h], by simp [List.getD, h]⟩

theorem get_imap [Inhabited α] [Inhabited β] (f : Hyper (α → β)) (h : n < L.length) :
    (L.imap f).get n = f (L.get n) := by transfer i [h]; simp [List.getD, h]

theorem length_flatten_le {U : Hyper (List (List α))} (h : ∀ L ∈ U, L.length ≤ n) :
    U.flatten.length ≤ U.length * n := by
  transfer i [h]
  simpa using List.sum_le_length_nsmul ((U.seq i).map List.length) (n.seq i) (by simpa)

theorem exists_list_max [LinearOrder β] (h : L ≠ nil) (f : Hyper (α → β)) :
    ∃ a ∈ L, ∀ b ∈ L, f b ≤ f a := by
  classical
  transfer i [h]
  have : (L.seq i).toFinset.Nonempty := by simpa
  simpa using Finset.exists_max_image _ (f.seq i) this

variable [Scale]

theorem Small.length_flatten {U : Hyper (List (List α))}
    (h : U.length.Small) (h' : ∀ L ∈ U, L.length.Small) :
    U.flatten.length.Small := by
  by_cases he : U = nil
  · simpa [he] using h
  obtain ⟨M, hM, hmax⟩ : ∃ M ∈ U, ∀ L ∈ U, L.length ≤ M.length :=
    exists_list_max he (std List.length)
  exact (h.mul (h' _ hM)).mono (length_flatten_le hmax)

end Hyperfinite.Hyper

end

end OAI.Analysis.AsymptoticField
