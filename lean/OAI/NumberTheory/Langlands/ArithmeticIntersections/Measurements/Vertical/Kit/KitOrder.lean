module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Offer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.OscBasic

/-! Order properties and equivariance of kits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit

open OC Oscillator

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L L' : Type}

private theorem fresh_perm (D A B : Finset Var) :
    ∃ e : Equiv.Perm Var, (∀ i ∈ D, e i = i) ∧ ∀ i ∈ A, e i ∈ B → e i ∈ D := by
  induction A using Finset.induction with
  | empty => exact ⟨.refl _, by simp⟩
  | @insert i A hi ih =>
    obtain ⟨e,hfix,h⟩ := ih
    by_cases hd : e i ∈ D
    · exact ⟨e, hfix, by simpa using And.intro (fun _ => hd) h⟩
    obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset (D ∪ B ∪ A.image e)
    simp only [Finset.mem_union, not_or] at hj
    refine ⟨e.trans (Equiv.swap (e i) j), ?_, ?_⟩
    · intro k hk
      rw [Equiv.trans_apply, hfix k hk]
      exact Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hd)
        (ne_of_mem_of_not_mem hk hj.1.1)
    · intro k hk
      rw [Equiv.trans_apply]
      rcases Finset.mem_insert.mp hk with rfl|hk
      · rw [Equiv.swap_apply_left]
        exact fun h => (hj.1.2 h).elim
      · have hki := ne_of_mem_of_not_mem hk hi
        have hkj := ne_of_mem_of_not_mem (Finset.mem_image_of_mem e hk) hj.2
        rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hki) hkj]
        exact h k hk

variable (K A B : Kit s p N L)

/-- A name permutation fixes an old kit's domain pointwise. -/
def Fixes (e : Equiv.Perm Var) : Prop := ∀ i ∈ K.osc.dom, e i = i

theorem exists_apart : ∃ e, K.Fixes e ∧ K.Apart (A.rename e) B := by
  obtain ⟨e,hfix,h⟩ := fresh_perm K.osc.dom A.osc.dom B.osc.dom
  refine ⟨e, hfix, ?_⟩
  intro i hi
  change i ∈ A.osc.dom.map e.toEmbedding at hi
  obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
  exact h i hi'

variable {K A B} {C K' A' B' : Kit s p N L}

@[simp] theorem apart_self_left (K B : Kit s p N L) : K.Apart K B := fun _ h _ => h

@[simp] theorem apart_self_right (K A : Kit s p N L) : K.Apart A K := fun _ _ h => h

theorem Apart.symm (h : K.Apart A B) : K.Apart B A := fun i h₁ h₂ => h i h₂ h₁

theorem Apart.mono (h : K.Apart A B) (hK : K.Sub K') (ha : A'.Sub A) (hb : B'.Sub B) :
    K'.Apart A' B' :=
  fun i h₁ h₂ => hK.osc.dom (h i (ha.osc.dom h₁) (hb.osc.dom h₂))

theorem Apart.trans (h : K.Apart A B) (h' : A.Apart C B) : K.Apart C B :=
  fun i h₁ h₂ => h i (h' i h₁ h₂) h₂

theorem Apart.union_left (h : K.Apart A C) (h' : K.Apart B C) : K.Apart (A.union B) C :=
  fun i hi => (Finset.mem_union.mp hi).elim (h i) (h' i)

theorem Apart.pull (h : K.Apart A B) (g : L' → L) : (K.pull g).Apart (A.pull g) (B.pull g) := h

theorem Apart.shift (h : K.Apart A B) (t) : (K.shift t).Apart (A.shift t) (B.shift t) := h

theorem Apart.rename (h : K.Apart A B) (e) : (K.rename e).Apart (A.rename e) (B.rename e) := by
  intro i hi
  change i ∈ A.osc.dom.map e.toEmbedding at hi
  change i ∈ B.osc.dom.map e.toEmbedding → i ∈ K.osc.dom.map e.toEmbedding
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  simpa using h j hj

theorem Apart.compat (h : K.Apart A B) (ha : K.Sub A) (hb : K.Sub B) : A.Compat B := by
  intro i h₁ h₂
  have hk := h i h₁ h₂
  exact ⟨(ha.osc.port _ hk).trans (hb.osc.port _ hk).symm,
    (ha.osc.delta _ hk).trans (hb.osc.delta _ hk).symm⟩

@[simp] theorem empty_apart : empty.Apart A B ↔ Disjoint A.osc.dom B.osc.dom := by
  simp [Apart, Finset.disjoint_left, Osc.empty]

theorem Fixes.mono {e} (h : K.Fixes e) (ha : A.Sub K) : A.Fixes e :=
  fun i hi => h i (ha.osc.dom hi)

theorem Fixes.symm {e} (h : K.Fixes e) : K.Fixes e.symm :=
  fun i hi => e.symm_apply_eq.mpr (h i hi).symm

theorem Fixes.trans {e e'} (h : K.Fixes e) (h' : K.Fixes e') : K.Fixes (e.trans e') := by
  intro i hi
  rw [Equiv.trans_apply, h i hi, h' i hi]

section add

variable (K A B : Kit s p N L)

@[simp] theorem add_empty : K.add ∅ = K := Kit.ext rfl (Set.union_empty _)

theorem add_add (S T) : (K.add S).add T = K.add (S ∪ T) :=
  Kit.ext rfl (Set.union_assoc ..)

theorem union_add (S) : K.union (A.add S) = (K.union A).add S :=
  Kit.ext rfl (Set.union_assoc ..).symm

theorem add_union (S) : (K.add S).union A = (K.union A).add S :=
  Kit.ext rfl (Set.union_right_comm ..)

theorem pull_add (g : L' → L) (S) :
    (K.add S).pull g = (K.pull g).add ((fun a => a.pull g) '' S) :=
  Kit.ext rfl (Set.image_union ..)

theorem rename_add (e S) :
    (K.add S).rename e = (K.rename e).add ((fun a => a.rename e) '' S) :=
  Kit.ext rfl (Set.image_union ..)

theorem shift_add_stock (t S) :
    (K.add S).shift t = (K.shift t).add ((fun a => a.shift t) '' S) :=
  Kit.ext rfl (Set.image_union ..)

variable {K A} {S : Set (Offer s p N L)}

theorem add_eq_of_subset (h : S ⊆ K.stock) : K.add S = K :=
  Kit.ext rfl (Set.union_eq_left.mpr h)

theorem Sub.add_sub (h : K.Sub A) (hS : S ⊆ A.stock) : (K.add S).Sub A :=
  ⟨h.osc, Set.union_subset h.stock hS⟩

end add

@[refl, simp] theorem Sub.refl (K : Kit s p N L) : K.Sub K := ⟨.refl _, Set.Subset.rfl⟩

theorem Sub.trans (h : A.Sub B) (k : B.Sub C) : A.Sub C :=
  ⟨h.osc.trans k.osc, h.stock.trans k.stock⟩

theorem Sub.antisymm (h : A.Sub B) (k : B.Sub A) : A = B :=
  Kit.ext (h.osc.antisymm k.osc) (h.stock.antisymm k.stock)

theorem Sub.compat (h : A.Sub B) : A.Compat B := h.osc.compat

theorem Sub.compat_of (h : A.Sub C) (k : B.Sub C) : A.Compat B := h.osc.compat_of k.osc

@[refl] theorem Compat.refl (K : Kit s p N L) : K.Compat K := Osc.Compat.refl _

@[symm] theorem Compat.symm (h : A.Compat B) : B.Compat A := Osc.Compat.symm h

@[simp] theorem sub_add : ∀ {S}, K.Sub (K.add S) :=
  fun {_} => ⟨.refl _, Set.subset_union_left⟩

@[simp] theorem empty_sub : empty.Sub K := ⟨Osc.empty_sub, Set.empty_subset _⟩

@[simp] theorem sub_union_left : A.Sub (A.union B) :=
  ⟨Osc.sub_union_left, Set.subset_union_left⟩

theorem Compat.sub_union_right (h : A.Compat B) : B.Sub (A.union B) :=
  ⟨Osc.Compat.sub_union_right h, Set.subset_union_right⟩

theorem Sub.union (h : A.Sub C) (k : B.Sub C) : (A.union B).Sub C :=
  ⟨h.osc.union k.osc, Set.union_subset h.stock k.stock⟩

theorem Compat.union_left (h : A.Compat C) (k : B.Compat C) : (A.union B).Compat C :=
  Osc.Compat.union_left h k

theorem Compat.union_right (h : A.Compat B) (k : A.Compat C) : A.Compat (B.union C) :=
  Osc.Compat.union_right h k

theorem Compat.union_comm (h : A.Compat B) : A.union B = B.union A :=
  Kit.ext (Osc.Compat.union_comm h) (Set.union_comm ..)

theorem Sub.union_left (h : A.Sub B) : A.union B = B :=
  (h.union (.refl _)).antisymm h.compat.sub_union_right

theorem Sub.union_right (h : A.Sub B) : B.union A = B :=
  ((Sub.refl _).union h).antisymm sub_union_left

@[simp] theorem empty_union : empty.union K = K := empty_sub.union_left

@[simp] theorem union_empty : K.union empty = K := empty_sub.union_right

@[simp] theorem union_self : K.union K = K := (Sub.refl _).union_left

theorem union_assoc (A B C : Kit s p N L) : (A.union B).union C = A.union (B.union C) :=
  Kit.ext Osc.union_assoc (Set.union_assoc ..)

@[simp] theorem sub_insert {o r Z} : K.Sub (K.insert o r Z) := ⟨Osc.sub_insert, Set.Subset.rfl⟩

theorem union_insert (A B : Kit s p N L) (o r Z) :
    A.union (B.insert o r Z) = (A.union B).insert o r Z :=
  Kit.ext Osc.union_assoc.symm rfl

theorem Sub.pull (h : A.Sub B) (g : L' → L) : (A.pull g).Sub (B.pull g) :=
  ⟨h.osc.pull _, Set.image_mono h.stock⟩

theorem Compat.pull (h : A.Compat B) (g : L' → L) : (A.pull g).Compat (B.pull g) :=
  Osc.Compat.pull _ h

@[simp] theorem pull_empty (g : L' → L) : (empty : Kit s p N L).pull g = empty :=
  Kit.ext (Osc.pull_empty _) (Set.image_empty _)

theorem pull_union (A B : Kit s p N L) (g : L' → L) :
    (A.union B).pull g = (A.pull g).union (B.pull g) :=
  Kit.ext (Osc.pull_union _) (Set.image_union ..)

theorem pull_insert (K : Kit s p N L) (o r Z) (g : L' → L) :
    (K.insert o r Z).pull g = (K.pull g).insert o r (Z ∘ g) :=
  Kit.ext (Osc.pull_insert _) rfl

theorem Sub.rename (h : A.Sub B) (e : Equiv.Perm Var) : (A.rename e).Sub (B.rename e) :=
  ⟨h.osc.rename _, Set.image_mono h.stock⟩

theorem Compat.rename (h : A.Compat B) (e : Equiv.Perm Var) : (A.rename e).Compat (B.rename e) :=
  Osc.Compat.rename _ h

@[simp] theorem rename_empty (e : Equiv.Perm Var) : (empty : Kit s p N L).rename e = empty :=
  Kit.ext (Osc.rename_empty _) (Set.image_empty _)

theorem rename_union (A B : Kit s p N L) (e : Equiv.Perm Var) :
    (A.union B).rename e = (A.rename e).union (B.rename e) :=
  Kit.ext (Osc.rename_union _) (Set.image_union ..)

theorem rename_insert (K : Kit s p N L) (o r Z) (e : Equiv.Perm Var) :
    (K.insert o r Z).rename e = (K.rename e).insert (e o) r (fun l => MvPolynomial.rename e (Z l)) :=
  Kit.ext (Osc.rename_insert _) rfl

theorem Sub.shift (h : A.Sub B) (t : ℝ) : (A.shift t).Sub (B.shift t) :=
  ⟨h.osc.shift _, Set.image_mono h.stock⟩

theorem Compat.shift (h : A.Compat B) (t : ℝ) : (A.shift t).Compat (B.shift t) :=
  Osc.Compat.shift _ h

@[simp] theorem shift_empty (t : ℝ) : (empty : Kit s p N L).shift t = empty :=
  Kit.ext (Osc.shift_empty _) (Set.image_empty _)

theorem shift_union (A B : Kit s p N L) (t : ℝ) :
    (A.union B).shift t = (A.shift t).union (B.shift t) :=
  Kit.ext (Osc.shift_union _) (Set.image_union ..)

theorem shift_insert (K : Kit s p N L) (o r Z) (t : ℝ) :
    (K.insert o r Z).shift t = (K.shift t).insert o (r.shift t) Z :=
  Kit.ext (Osc.shift_insert _) rfl

variable (K) (e e' : Equiv.Perm Var) (g : L' → L)

@[simp] theorem pull_id : K.pull id = K := Kit.ext rfl (Set.image_id _)

theorem pull_comp {L'' : Type} (h : L'' → L') :
    K.pull (g ∘ h) = (K.pull g).pull h :=
  Kit.ext rfl (by simp [Set.image_image, Offer.pull_comp])

@[simp] theorem rename_refl : K.rename (Equiv.refl _) = K :=
  Kit.ext Osc.rename_refl (by simp)

theorem rename_trans : K.rename (e.trans e') = (K.rename e).rename e' :=
  Kit.ext (Osc.rename_trans e e') (by simp [Offer.rename_trans, Set.image_image])

@[simp] theorem rename_symm : (K.rename e).rename e.symm = K := by simp [← rename_trans]

@[simp] theorem rename_symm' : (K.rename e.symm).rename e = K := by simp [← rename_trans]

@[simp] theorem shift_zero : K.shift 0 = K := Kit.ext Osc.shift_zero (by simp)

theorem shift_add (t u) : K.shift (t+u) = (K.shift t).shift u :=
  Kit.ext (Osc.shift_add t u) (by simp [Offer.shift_add, Set.image_image])

theorem pull_rename : (K.rename e).pull g = (K.pull g).rename e :=
  Kit.ext rfl (by simp [Set.image_image]; rfl)

theorem pull_shift (t) : (K.shift t).pull g = (K.pull g).shift t :=
  Kit.ext rfl (by simp [Set.image_image]; rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit
