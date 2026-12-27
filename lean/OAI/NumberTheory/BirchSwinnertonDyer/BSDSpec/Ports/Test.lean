module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Short stars on ℕ for the analytic open port

These tests give complexes over all finite faces of ℕ by taking
limits. We use the same star convention as the Laurent specification,
but need just color-independent short stars (hence omit that
coordinate).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false

open scoped ContDiff

/-- A test is a short star: finite face on ℕ, with a root (= center)
in the face, and windows on each spoke from the root to a leaf.

Only the leaf windows are used (others don't affect the preorder). In
particular zero windows are allowed, even as a leaf window (giving empty
mask). Time argument leaf minus root and width in leaf units. -/
@[ext]
structure Test where
  face : Finset ℕ
  root : ℕ
  root_mem : root ∈ face
  wind : ℕ → ℝ → ℝ
  nonneg (i t) : 0 ≤ wind i t
  smooth (i) : ContDiff ℝ ∞ (wind i)
  compact (i) : HasCompactSupport (wind i)
  short (i) : i ∈ face → i ≠ root →
    ∃ l h, h - l < 1/2 ∧ ∀ t, 0 < wind i t → t ∈ Set.Icc l h

namespace Test

variable (a : Test)

def Leaf (i : ℕ) : Prop := i ∈ a.face ∧ i ≠ a.root

/-- Mask on assignments of times and depths. -/
def mask (t d : ℕ → ℝ) : Prop :=
  (∀ i ∈ a.face, 0 < d i) ∧
    ∀ i, a.Leaf i →
      d i + Real.exp (t a.root - t i) * d a.root < a.wind i (t i - t a.root)

/-- Left to right reads restriction to the right. -/
instance : Preorder Test where
  le a b := a.face ⊆ b.face ∧ b.mask ≤ a.mask
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩

end Test

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
