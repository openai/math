module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark

structure Beat (m : ℤ) where
  X : Type
  [finite : Fintype X]
  wt : X → ℤ
  star : X
  pos x : 0 < wt x
  top : wt star = m
  bound x : x ≠ star → wt x < m
  q : X → X → X → ℚ
  weight {x y z} : q x y z ≠ 0 → wt x = wt y + wt z
  assoc : ∀ x y z w, ∑ t, q x t w * q t y z = ∑ t, q x y t * q t z w

attribute [instance] Beat.finite
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
