module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Truncating jets on selected derivative words
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Lower set of derivative multi-indices including order zero. -/
structure Mask (ι : Type) where
  words : Set (List ι)
  nil' : [] ∈ words
  sub' {u v} : u.Sublist v → v ∈ words → u ∈ words
  perm' {u v} : u.Perm v → u ∈ words → v ∈ words

namespace Mask

variable {ι κ : Type} {u v : List ι}

instance : Membership (List ι) (Mask ι) where
  mem m w := w ∈ m.words

@[simp] theorem nil (m : Mask ι) : [] ∈ m := m.nil'
theorem sub (m : Mask ι) : u.Sublist v → v ∈ m → u ∈ m := m.sub'
theorem perm (m : Mask ι) : u.Perm v → u ∈ m → v ∈ m := m.perm'

@[ext] theorem ext {m n : Mask ι} (h : ∀ w, w ∈ m ↔ w ∈ n) : m = n := by
  have hset : m.words = n.words := Set.ext h
  cases m
  cases n
  cases hset
  rfl

instance : PartialOrder (Mask ι) where
  le m n := ∀ ⦃w⦄, w ∈ m → w ∈ n
  le_refl _ := fun _ h => h
  le_trans _ _ _ h g := fun _ p => g (h p)
  le_antisymm _ _ h g := ext fun _ => ⟨fun a => h a, fun a => g a⟩

instance : OrderTop (Mask ι) where
  top := ⟨Set.univ, trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  le_top _ := fun _ _ => trivial

@[simp] theorem mem_top (w : List ι) : w ∈ (⊤ : Mask ι) := trivial

/-- Total derivative cutoff. -/
def limit (n : ℕ) : Mask ι where
  words := {w | w.length ≤ n}
  nil' := Nat.zero_le _
  sub' h hv := h.length_le.trans hv
  perm' h hu := h.length_eq.ge.trans hu

/-- Squarefree derivative words. -/
def simple : Mask ι where
  words := {w | w.Nodup}
  nil' := List.nodup_nil
  sub' h hv := List.Nodup.sublist h hv
  perm' h hu := h.nodup_iff.mp hu

/-- Use `m` on selected coordinates. -/
def via (m : Mask κ) (l : ι → Option κ) : Mask ι where
  words := {w | w.filterMap l ∈ m}
  nil' := m.nil
  sub' h := m.sub (h.filterMap _)
  perm' h := m.perm (h.filterMap _)

abbrev left (m : Mask ι) : Mask (ι ⊕ κ) := m.via (Sum.elim some (fun _ => none))
abbrev right (m : Mask κ) : Mask (ι ⊕ κ) := m.via (Sum.elim (fun _ => none) some)

theorem mem_limit {n : ℕ} : u ∈ limit n ↔ u.length ≤ n := Iff.rfl
theorem mem_simple : u ∈ simple ↔ u.Nodup := Iff.rfl
theorem mem_via {m : Mask κ} {l : ι → Option κ} :
    u ∈ m.via l ↔ u.filterMap l ∈ m := Iff.rfl

@[simp] theorem top_via (l : ι → Option κ) : (⊤ : Mask κ).via l = ⊤ :=
  ext fun _ => Iff.rfl

/-- Words remaining after `w`. -/
def after (m : Mask ι) (w : List ι) (hw : w ∈ m) : Mask ι where
  words := {u | u ++ w ∈ m}
  nil' := hw
  sub' h := m.sub (h.append (.refl w))
  perm' h := m.perm (h.append_right _)

theorem mem_after {m : Mask ι} {h : v ∈ m} : u ∈ m.after v h ↔ u ++ v ∈ m :=
  Iff.rfl

theorem after_le (m : Mask ι) (h : v ∈ m) : m.after v h ≤ m :=
  fun _ => m.sub (List.sublist_append_left _ _)

end Mask

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
