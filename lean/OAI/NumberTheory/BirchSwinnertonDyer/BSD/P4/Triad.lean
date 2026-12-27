module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset

/-!
# Three-state cube shapes

For resolving a cube by iterated kernels: primal vertex `(∅,s)` is the cube
vertex at `s`, vertex `(k,s)` its iterated kernel in directions `k`. A line is a
variation through all three states in one direction (to be a short exact sequence).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


variable {I : Type*}

/-- Three-state cube shape. -/
@[ext] structure Triad (J : Finset I) where
  k : Finset I
  s : Finset I
  k_sub : k ⊆ J
  s_sub : s ⊆ J
  disjoint : Disjoint k s

namespace Triad

variable {J : Finset I}

instance : PartialOrder (Triad J) where
  le a b := b.k ⊆ a.k ∧ a.s ⊆ b.s
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Triad.ext (le_antisymm h'.1 h.1) (le_antisymm h.2 h'.2)

theorem le_def (a b : Triad J) : a ≤ b ↔ b.k ⊆ a.k ∧ a.s ⊆ b.s := Iff.rfl

instance : Finite (Triad J) :=
  Finite.of_injective (fun a =>
    ((⟨a.k, Finset.mem_powerset.mpr a.k_sub⟩ : ↥J.powerset),
     (⟨a.s, Finset.mem_powerset.mpr a.s_sub⟩ : ↥J.powerset))) (by rintro ⟨⟩ ⟨⟩; simp)

/-- Subsets (as in `Subsets`). -/
abbrev Corner (J : Finset I) := {t : Finset I // t ⊆ J}

/-- Underlying cube vertex. -/
abbrev base (a : Triad J) : Corner J := ⟨a.s,a.s_sub⟩


theorem base_mono : Monotone (base (J := J)) := fun _ _ h => h.2

/-- Primal embedding. -/
def primal (t : Corner J) : Triad J := ⟨∅, t.val, by simp, t.2, by simp⟩

@[simp] theorem primal_k (t : Corner J) : (primal t).k = ∅ := rfl

@[simp] theorem primal_s (t : Corner J) : (primal t).s = t.val := rfl

@[simp] theorem primal_base (t : Corner J) : (primal t).base = t := rfl

theorem primal_mono : Monotone (primal (J := J)) := fun _ _ h => ⟨le_rfl,h⟩

@[simp] theorem primal_le_primal (t u : Corner J) : primal t ≤ primal u ↔ t ≤ u :=
  ⟨fun h => h.2, fun h => primal_mono h⟩

theorem primal_of_empty {a : Triad J} (h : a.k = ∅) : primal a.base = a :=
  Triad.ext h.symm rfl

theorem le_primal (a : Triad J) (t : Corner J) : a ≤ primal t ↔ a.base ≤ t :=
  ⟨fun h => h.2, fun h => ⟨Finset.empty_subset _,h⟩⟩

variable [DecidableEq I]

/-- Through all three states in direction `i`. -/
structure Line (i : I) (a b c : Triad J) : Prop where
  left : a.k = insert i b.k
  right : c.s = insert i b.s
  k : c.k = b.k
  s : a.s = b.s

namespace Line
variable {i : I} {a b c : Triad J}

theorem mem_left (h : Line i a b c) : i ∈ a.k := by simp [h.left]

theorem mem_right (h : Line i a b c) : i ∈ c.s := by simp [h.right]


theorem notMem_s (h : Line i a b c) : i ∉ b.s := by
  rw [← h.s]; exact Finset.disjoint_left.mp a.disjoint h.mem_left

theorem notMem_k (h : Line i a b c) : i ∉ b.k := by
  rw [← h.k]; exact Finset.disjoint_left.mp c.disjoint.symm h.mem_right

theorem mem (h : Line i a b c) : i ∈ J := a.k_sub h.mem_left

theorem fst (h : Line i a b c) : a ≤ b :=
  ⟨by rw [h.left]; exact Finset.subset_insert .., h.s.le⟩

theorem snd (h : Line i a b c) : b ≤ c :=
  ⟨h.k.le, by rw [h.right]; exact Finset.subset_insert ..⟩

end Line

/-- View a smaller triad in kernel state in a new direction. -/
def kernel {i : I} {K : Finset I} (hi : i ∉ K) (hj : insert i K = J)
    (a : Triad K) : Triad J where
  k := insert i a.k
  s := a.s
  k_sub := hj ▸ Finset.insert_subset_insert _ a.k_sub
  s_sub := hj ▸ a.s_sub.trans (Finset.subset_insert ..)
  disjoint := Finset.disjoint_insert_left.mpr ⟨fun h => hi (a.s_sub h),a.disjoint⟩

theorem kernel_mono {i : I} {K : Finset I} (hi : i ∉ K) (hj : insert i K = J) :
    Monotone (kernel hi hj) :=
  fun _ _ h => ⟨Finset.insert_subset_insert _ h.1, h.2⟩


theorem Line.ker {i : I} {K : Finset I} {a b c : Triad K} (h : Line i a b c)
    {j : I} (hj : j ∉ K) (he : insert j K = J) :
    Line i (kernel hj he a) (kernel hj he b) (kernel hj he c) := by
  refine ⟨?_, h.right, congrArg (insert j) h.k, h.s⟩
  change insert j a.k = insert i (insert j b.k)
  rw [h.left, Finset.insert_comm]

end Triad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
