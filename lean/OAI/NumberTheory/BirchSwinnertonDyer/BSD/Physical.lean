module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Support
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Countable

/-!
# Test-axis names

For integral models we use real numbers as axis names. These are interpreted
in the realization via a fixed injection with image avoiding 0, so that 0
itself can serve as spare axis in refinement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

/-- Test-axis name to physical axis in refinement. -/
def phy : ℝ ↪ {x : ℝ // x ≠ 0} where
  toFun x := ⟨Real.exp x, (Real.exp_pos x).ne'⟩
  inj' _ _ h := Real.exp_injective (congrArg Subtype.val h)

/-- Test-axis name to physical axis. -/
def realAxis : ℝ ↪ ℝ where
  toFun x := (phy x).1
  inj' := Subtype.val_injective.comp phy.injective

theorem realAxis_ne (x : ℝ) : realAxis x ≠ 0 := (phy x).2

/-- Test-axis names interpreted as physical support. -/
def physical (s : Set ℝ) : Set ℝ :=
  Subtype.val '' (phy '' s)

variable {s t : Set ℝ}

theorem physical_eq_image (s : Set ℝ) : physical s = realAxis '' s :=
  Set.image_image _ _ _

@[simp] theorem mem_physical {x : ℝ} : realAxis x ∈ physical s ↔ x ∈ s := by
  rw [physical_eq_image, realAxis.injective.mem_set_image]

theorem physical_mono (h : s ⊆ t) : physical s ⊆ physical t :=
  Set.image_mono (Set.image_mono h)

theorem physical_disjoint (h : Disjoint s t) : Disjoint (physical s) (physical t) := by
  rw [physical_eq_image, physical_eq_image]
  exact Set.disjoint_image_of_injective realAxis.injective h

theorem physical_countable (h : s.Countable) : (physical s).Countable :=
  (h.image _).image _

theorem physical_finite (h : s.Finite) : (physical s).Finite :=
  (h.image _).image _

@[simp] theorem physical_empty : physical ∅ = ∅ := by
  simp [physical_eq_image]

@[simp] theorem physical_singleton (x : ℝ) : physical {x} = {realAxis x} := by
  simp [physical_eq_image]

@[simp] theorem physical_union (s t : Set ℝ) : physical (s ∪ t) = physical s ∪ physical t := by
  simp [physical_eq_image, Set.image_union]

theorem physical_inter (s t : Set ℝ) : physical (s ∩ t) = physical s ∩ physical t := by
  rw [physical_eq_image, physical_eq_image, physical_eq_image]
  exact Set.image_inter realAxis.injective

@[simp] theorem zero_notMem_physical (s : Set ℝ) : (0:ℝ) ∉ physical s := by
  rw [physical_eq_image]
  rintro ⟨x, _, hx⟩
  exact realAxis_ne x hx

end BSD.P4

namespace BSD.Log.Support

open BSD.P4

variable {R : Type*} [Ring R]

def live (M : Support ℝ R) : Support ℝ R where
  atSet s := M (physical s)
  mono _ _ h := M.mono (physical_mono h)
  commute h := M.commute (physical_disjoint h)

theorem live_apply (M : Support ℝ R) (s : Set ℝ) : M.live s = M (physical s) := rfl

end BSD.Log.Support

end OAI.NumberTheory.BirchSwinnertonDyer
