module

public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Order.ModularLattice

/-!
# Directed interval lengths

Part of the single-lattice approach to sections (Paper 9, sw-slopes).
A gap is a possibly infinite length on intervals, additive and invariant under transposition,
represented as a two-argument function on all pairs: `g x y` measures x modulo y.
No faithfulness assumed. Finite faithful version: see `Ranked'.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open scoped ENNReal

/-- Directed length function. -/
structure Gap (α : Type*) [Lattice α] where
  run : α → α → ℝ≥0∞
  zero {x y} (h : x ≤ y) : run x y = 0
  add {x y z} (h : y ≤ x) (k : z ≤ y) : run x y + run y z = run x z
  sup (x y) : run (x ⊔ y) y = run x y
  inf (x y) : run x (x ⊓ y) = run x y

namespace Gap

variable {α : Type*} [Lattice α]

instance : CoeFun (Gap α) (fun _ => α → α → ℝ≥0∞) := ⟨Gap.run⟩

@[ext]
theorem ext {g g' : Gap α} (h : ∀ x y, g x y = g' x y) : g = g' := by
  cases g; cases g'
  congr
  exact funext fun _ => funext (h _)

attribute [simp] Gap.sup Gap.inf

variable (g : Gap α) {x y z u v : α}

@[simp] theorem self (x : α) : g x x = 0 := g.zero le_rfl

/-- Split x modulo z at any intermediate y above z, not necessarily below x. -/
theorem split (x : α) (h : z ≤ y) : g x z = g x y + g (x ⊓ y) z := by
  have e : x ⊓ y ⊓ z = x ⊓ z := by rw [inf_assoc, inf_of_le_right h]
  calc g x z
    _ = g x (x ⊓ y ⊓ z) := by rw [e, g.inf]
    _ = g x (x ⊓ y) + g (x ⊓ y) (x ⊓ y ⊓ z) :=
      (g.add inf_le_left inf_le_left).symm
    _ = _ := by rw [g.inf, g.inf]

/-- Split x modulo z at any y below x. -/
theorem split' (h : y ≤ x) (z : α) : g x z = g x (y ⊔ z) + g y z := by
  have e : x ⊔ (y ⊔ z) = x ⊔ z := by rw [← sup_assoc, sup_of_le_left h]
  calc g x z
    _ = g (x ⊔ (y ⊔ z)) z := by rw [e, g.sup]
    _ = g (x ⊔ (y ⊔ z)) (y ⊔ z) + g (y ⊔ z) z :=
      (g.add le_sup_right le_sup_right).symm
    _ = _ := by rw [g.sup, g.sup]

theorem mono_left (h : x ≤ y) : g x z ≤ g y z := by
  rw [g.split' h]; exact le_add_self

theorem anti_right (h : y ≤ z) : g x z ≤ g x y := by
  rw [g.split x h]; exact le_self_add

theorem mono (h : x ≤ u) (k : v ≤ y) : g x y ≤ g u v :=
  (g.mono_left h).trans (g.anti_right k)

theorem triangle (x y z : α) : g x z ≤ g x y + g y z := by
  calc g x z
    _ = g x (x ⊓ y ⊔ z) + g (x ⊓ y) z := g.split' inf_le_left z
    _ ≤ g x (x ⊓ y) + g y z := add_le_add (g.anti_right le_sup_left) (g.mono_left inf_le_right)
    _ = _ := by rw [g.inf]

theorem mono_left_zero (h : g x y = 0) : g x z ≤ g y z := by
  simpa only [h, zero_add] using g.triangle x y z

theorem anti_right_zero (h : g y z = 0) : g x z ≤ g x y := by
  simpa only [h, add_zero] using g.triangle x y z

theorem mono_zero (h : g x u = 0) (k : g v y = 0) : g x y ≤ g u v :=
  (g.mono_left_zero h).trans (g.anti_right_zero k)

theorem zero_trans (h : g x y = 0) (k : g y z = 0) : g x z = 0 :=
  nonpos_iff_eq_zero.mp ((g.mono_left_zero h).trans_eq k)

theorem congr_left (h : g x y = 0) (k : g y x = 0) : g x z = g y z :=
  le_antisymm (g.mono_left_zero h) (g.mono_left_zero k)

theorem congr_right (h : g y z = 0) (k : g z y = 0) : g x y = g x z :=
  le_antisymm (g.anti_right_zero k) (g.anti_right_zero h)

/-- Add an already-quotiented term on the left. -/
theorem trim_sup (x : α) (h : y ≤ z) : g (x ⊔ y) z = g x z := by
  rw [← g.sup, sup_assoc, sup_of_le_right h, g.sup]

/-- Add a redundant meet term on the right. -/
theorem trim_inf (h : x ≤ z) (y : α) : g x (y ⊓ z) = g x y := by
  rw [← g.inf, inf_comm y, ← inf_assoc, inf_of_le_left h, g.inf]

@[simp] theorem sup_diag (x y z : α) : g (x ⊔ z) (y ⊔ z) = g x (y ⊔ z) :=
  g.trim_sup x le_sup_right

@[simp] theorem inf_diag (x y z : α) : g (x ⊓ z) (y ⊓ z) = g (x ⊓ z) y :=
  g.trim_inf inf_le_right y

theorem sup_diag_le (x y z : α) : g (x ⊔ z) (y ⊔ z) ≤ g x y := by
  rw [g.sup_diag]; exact g.anti_right le_sup_left

theorem inf_diag_le (x y z : α) : g (x ⊓ z) (y ⊓ z) ≤ g x y := by
  rw [g.inf_diag]; exact g.mono_left inf_le_left

theorem diag (x y z : α) :
    g (x ⊔ z) (y ⊔ z) + g (x ⊓ z) (y ⊓ z) ≤ g x y := by
  rw [g.sup_diag, g.inf_diag, g.split x (show y ≤ y ⊔ z from le_sup_left)]
  exact add_le_add le_rfl (g.mono_left (inf_le_inf le_rfl le_sup_right))

theorem diag_eq [IsModularLattice α] (h : y ≤ x) (z : α) :
    g (x ⊔ z) (y ⊔ z) + g (x ⊓ z) (y ⊓ z) = g x y := by
  rw [g.sup_diag, g.inf_diag, g.split x (show y ≤ y ⊔ z from le_sup_left)]
  rw [inf_comm x (y ⊔ z), sup_inf_assoc_of_le _ h, inf_comm z x, sup_comm y (x ⊓ z), g.sup]

theorem cross (x y u v : α) :
    g (x ⊔ u) (y ⊔ v) + g (x ⊓ u) (y ⊓ v) ≤ g x y + g u v := by
  refine (add_le_add (g.triangle _ (y ⊔ u) _) (g.triangle _ (y ⊓ u) _)).trans ?_
  rw [add_add_add_comm]
  refine add_le_add (g.diag ..) ?_
  rw [sup_comm y, sup_comm y, inf_comm y, inf_comm y]
  exact g.diag ..

theorem sup_cross (x y u v : α) :
    g (x ⊔ u) (y ⊔ v) ≤ g x y + g u v :=
  le_self_add.trans (g.cross ..)

theorem inf_cross (x y u v : α) :
    g (x ⊓ u) (y ⊓ v) ≤ g x y + g u v :=
  le_add_self.trans (g.cross ..)

theorem sup_left (x y z : α) : g (x ⊔ y) z ≤ g x z + g y z := by
  simpa using g.sup_cross x z y z

theorem inf_right (x y z : α) : g x (y ⊓ z) ≤ g x y + g x z := by
  simpa using g.inf_cross x y x z

@[simp] theorem sup_zero : g (x ⊔ y) z = 0 ↔ g x z = 0 ∧ g y z = 0 := by
  simp only [← nonpos_iff_eq_zero]
  exact ⟨fun h => ⟨(g.mono_left le_sup_left).trans h, (g.mono_left le_sup_right).trans h⟩,
    fun h => (g.sup_left ..).trans (add_nonpos h.1 h.2)⟩

@[simp] theorem inf_zero : g x (y ⊓ z) = 0 ↔ g x y = 0 ∧ g x z = 0 := by
  simp only [← nonpos_iff_eq_zero]
  exact ⟨fun h => ⟨(g.anti_right inf_le_left).trans h, (g.anti_right inf_le_right).trans h⟩,
    fun h => (g.inf_right ..).trans (add_nonpos h.1 h.2)⟩

@[simp] theorem bot_left [OrderBot α] (x : α) : g ⊥ x = 0 := g.zero bot_le

@[simp] theorem top_right [OrderTop α] (x : α) : g x ⊤ = 0 := g.zero le_top

end Gap

universe u

variable {α : Type u} [CompleteLattice α]

/-- Continuity below in the first argument. -/
def Gap.Lower (g : Gap α) : Prop :=
  ∀ {ι : Type u} {x : ι → α}, Directed (· ≤ ·) x →
    ∀ y, g (⨆ i, x i) y = ⨆ i, g (x i) y

/-- Continuity above in the second argument. -/
def Gap.Upper (g : Gap α) : Prop :=
  ∀ {ι : Type u} {y : ι → α}, Directed (· ≥ ·) y →
    ∀ x, g x (⨅ i, y i) = ⨆ i, g x (y i)

/-- Meets preserve directed joins. -/
class MeetCont (α : Type u) [CompleteLattice α] : Prop where
  inf_iSup_dir {ι : Type u} {y : ι → α} (hy : Directed (· ≤ ·) y) (x : α) :
    x ⊓ (⨆ i, y i) = ⨆ i, x ⊓ y i

export MeetCont (inf_iSup_dir)

theorem iSup_inf_dir [MeetCont α] {ι : Type u} {x : ι → α} (hx : Directed (· ≤ ·) x) (y : α) :
    (⨆ i, x i) ⊓ y = ⨆ i, x i ⊓ y := by
  rw [inf_comm, inf_iSup_dir hx]
  simp_rw [inf_comm y]

end OAI.NumberTheory.Langlands.BlochKato.Section
