module

public import OAI.NumberTheory.Langlands.Fock.Basic
public import Mathlib.Data.Fintype.Powerset

/-! Finite cuts. Reassociation and enumeration. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

variable {ι : Type} {a b c ab bc abc : Finset ι}

namespace Cut

theorem assoc (p : Cut a b ab) (q : Cut ab c abc) :
    ∃ bc, Cut b c bc ∧ Cut a bc abc := by
  classical
  refine ⟨_, .union (q.disjoint.mono_left p.right), ?_, ?_⟩
  · exact Finset.disjoint_union_right.mpr ⟨p.disjoint, q.disjoint.mono_left p.left⟩
  · intro x
    rw [q.mem, p.mem, Finset.mem_union, or_assoc]

theorem unassoc (r : Cut b c bc) (s : Cut a bc abc) :
    ∃ ab, Cut a b ab ∧ Cut ab c abc :=
  let ⟨_, p, q⟩ := assoc r.flip s.flip
  ⟨_, p.flip, q.flip⟩

theorem card (p : Cut a b c) : c.card = a.card + b.card := by
  classical
  rw [p.eq_union, Finset.card_union_of_disjoint p.disjoint]

theorem sdiff [DecidableEq ι] (h : a ⊆ c) : Cut a (c \ a) c := by
  constructor
  · exact Finset.disjoint_sdiff
  · intro x
    rw [Finset.mem_sdiff]
    by_cases k : x ∈ a
    · simp [k, h k]
    · simp [k]

theorem cancel {b' : Finset ι} (p : Cut a b c) (q : Cut a b' c) : b = b' := by
  ext x
  by_cases k : x ∈ a
  · exact iff_of_false (Finset.disjoint_left.mp p.disjoint k)
      (Finset.disjoint_left.mp q.disjoint k)
  · simpa [k] using (show x ∈ a ∨ x ∈ b ↔ x ∈ a ∨ x ∈ b' from p.mem.symm.trans q.mem)

theorem eq_sdiff [DecidableEq ι] (p : Cut a b c) : b = c \ a :=
  p.cancel (sdiff p.left)

end Cut

/-- The finite type of cuts of a grade. -/
structure Cuts (c : Finset ι) where
  l : Finset ι
  r : Finset ι
  cut : Cut l r c

@[instance_reducible]
def Cut.parts (p : Cut a b c) : Cuts c := ⟨a, b, p⟩

namespace Cuts

theorem ext {x y : Cuts c} (h : x.l = y.l) : x = y := by
  cases x; cases y; cases h
  rename_i p _ q
  cases p.cancel q
  rfl

def equiv [DecidableEq ι] (c : Finset ι) : Cuts c ≃ c.powerset where
  toFun x := ⟨x.l, Finset.mem_powerset.mpr x.cut.left⟩
  invFun x := (Cut.sdiff (Finset.mem_powerset.mp x.2)).parts
  left_inv _ := ext rfl
  right_inv _ := rfl

instance (c : Finset ι) : Fintype (Cuts c) := by
  classical
  exact Fintype.ofEquiv _ (equiv c).symm

end Cuts
end OAI.NumberTheory.Langlands.Fock
