module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A sequence of charged steps, read in forward order
(backwards along the generator). -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

set_option autoImplicit false
@[expose] public section
noncomputable section

structure Turn (X : Type) where
  go : X → X
  cost : X → ℝ

abbrev Drive (X : Type) := ℕ → Turn X

namespace Drive

variable {X : Type} (d : Drive X)

def orbit : ℕ → X → X
  | 0, x => x
  | n+1, x => (d n).go (orbit n x)

lemma orbit_zero (x : X) : d.orbit 0 x = x := rfl
lemma orbit_succ (n : ℕ) (x : X) : d.orbit (n+1) x = (d n).go (d.orbit n x) := rfl

def tick (n : ℕ) (x : X) : ℝ := (d n).cost (d.orbit n x)

def total (n : ℕ) (x : X) : ℝ := ∑ i ∈ Finset.range n, d.tick i x

lemma total_zero (x : X) : d.total 0 x = 0 := Finset.sum_range_zero _
lemma total_succ (n : ℕ) (x : X) :
    d.total (n+1) x = d.total n x + d.tick n x := Finset.sum_range_succ _ _

def drop (m : ℕ) : Drive X := fun n => d (m + n)

lemma orbit_add (m n : ℕ) (x : X) :
    d.orbit (m + n) x = (d.drop m).orbit n (d.orbit m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, orbit_succ, orbit_succ, ih]; rfl

lemma tick_add (m n : ℕ) (x : X) :
    d.tick (m + n) x = (d.drop m).tick n (d.orbit m x) := by
  rw [tick, orbit_add]; rfl

lemma total_add (m n : ℕ) (x : X) :
    d.total (m + n) x = d.total m x + (d.drop m).total n (d.orbit m x) := by
  induction n with
  | zero => rw [total_zero, Nat.add_zero, add_zero]
  | succ n ih => rw [← Nat.add_assoc, total_succ, ih, total_succ, tick_add, add_assoc]

end Drive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat
