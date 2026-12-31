module

public import Mathlib.Algebra.Order.Group.Lattice
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Poles

Abstract pole space for TP. A vector lattice, with additive monotone width, and
an embedded plane of "box" poles. Box convention is (upper, **negative** lower),
so signed width is sum of coordinates. A box with negative width is allowed as a
formal budget; its volume is zero by definition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

class Poles (P : Type) [AddCommGroup P] [Lattice P] [Module ℝ P] where
  /-- Signed width. -/
  width : P →ₗ[ℝ] ℝ
  /-- Box pole. -/
  box : ℝ × ℝ →ₗ[ℝ] P
  /-- Least enclosing box. -/
  cover : P → ℝ × ℝ
  width_mono : Monotone width
  width_box (t) : width (box t) = t.1 + t.2
  box_le_box (s t) : box s ≤ box t ↔ s ≤ t
  cover_le (p t) : cover p ≤ t ↔ p ≤ box t

namespace Poles


variable (P : Type) [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

/-- Box basis. -/
def H : P := box (1,0)
/-- Box basis. -/
def J : P := box (0,1)

/-- Explicit-argument synonym of `box` for readability. -/
abbrev rect : ℝ × ℝ →ₗ[ℝ] P := box

variable {P} {ι : Type}

/-- Volume on finite contexts. -/
def vol (c : ι → P) : ℝ :=
  ∏ᶠ i, max (width (c i)) 0

instance : Poles (ℝ × ℝ) where
  width := LinearMap.fst _ _ _ + LinearMap.snd _ _ _
  box := LinearMap.id
  cover := id
  width_mono _ _ h := add_le_add h.1 h.2
  width_box _ := rfl
  box_le_box _ _ := Iff.rfl
  cover_le _ _ := Iff.rfl

attribute [simp] box_le_box width_box

@[simp] theorem cover_box (t) : cover (rect P t) = t := by
  exact eq_of_forall_ge_iff (fun _ => (cover_le _ _).trans (box_le_box _ _))

theorem le_box_cover (p : P) : p ≤ box (cover p) := (cover_le _ _).mp le_rfl

theorem box_mono : Monotone (rect P) := fun _ _ h => (box_le_box _ _).2 h

@[simp] theorem box_inf (s t) : rect P (s ⊓ t) = rect P s ⊓ rect P t := by
  apply eq_of_forall_le_iff
  intro p
  simp [rect, ← cover_le]
