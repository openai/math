module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Canonical
public import OAI.NumberTheory.BSD.FParts
import Mathlib.Tactic.NormNum

/-!
# Axes and scopes for marker changes

`x`, `z` are the vertical and horizontal axes, respectively.
`a`, `b` are used internally for the linking probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Spin

abbrev x : Axis := C07.vAxis .E
abbrev z : Axis := C07.hAxis .E

def a : Axis := ⟨.E, true, 2⟩
def b : Axis := ⟨.E, true, 3⟩

abbrev ab : Scope := {a, b}
abbrev xz : Scope := {x} ∪ {z}
def abx : Scope := ab ∪ {x}
def abxz : Scope := ab ∪ xz

theorem ne_xz : x ≠ z := C07.vAxis_ne_hAxis
theorem ne_ab : a ≠ b :=
  fun h => (show (2:ℝ) ≠ 3 by norm_num) (congrArg Axis.tag h)
theorem ne_ax : a ≠ x :=
  fun h => (show (2:ℝ) ≠ 0 by norm_num) (congrArg Axis.tag h)
theorem ne_az : a ≠ z :=
  fun h => (show (2:ℝ) ≠ 1 by norm_num) (congrArg Axis.tag h)
theorem ne_bx : b ≠ x :=
  fun h => (show (3:ℝ) ≠ 0 by norm_num) (congrArg Axis.tag h)
theorem ne_bz : b ≠ z :=
  fun h => (show (3:ℝ) ≠ 1 by norm_num) (congrArg Axis.tag h)

theorem a_mem : a ∈ ab := by simp [ab]
theorem b_mem : b ∈ ab := by simp [ab]
theorem x_mem : x ∈ xz := by simp [xz]
theorem z_mem : z ∈ xz := by simp [xz]

theorem ab_xz : FParts₂ ab xz abxz :=
  .of_disjoint (by
    apply Finset.disjoint_left.mpr
    simp only [ab, xz, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rintro i (rfl | rfl)
    · exact not_or.mpr ⟨ne_ax, ne_az⟩
    · exact not_or.mpr ⟨ne_bx, ne_bz⟩)

theorem ab_x : FParts₂ ab {x} abx :=
  .of_disjoint (ab_xz.disj.mono_right (Finset.singleton_subset_iff.mpr x_mem))

theorem abx_z : FParts₂ abx {z} abxz :=
  ⟨Finset.disjoint_singleton_right.mpr (by
      simp [abx, ab, ne_az.symm, ne_bz.symm, ne_xz.symm]),
    by rw [abx, Finset.union_assoc]; rfl⟩

theorem uni : Uniform abxz .E := by
  constructor <;> intro i hi <;>
    simp only [abxz, ab, xz, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi <;>
    rcases hi with (rfl | rfl) | (rfl | rfl) <;> rfl

theorem uni_ab : Uniform ab .E := uni.mono ab_xz.left
theorem uni_xz : Uniform xz .E := uni.mono ab_xz.right
theorem uni_abx : Uniform abx .E := uni.mono abx_z.left
theorem uni_x : Uniform {x} .E := uni_abx.mono ab_x.right

end OAI.NumberTheory.BSD.Spin
