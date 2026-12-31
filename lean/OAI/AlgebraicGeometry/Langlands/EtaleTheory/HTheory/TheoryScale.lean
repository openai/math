module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.DiagonalTheory
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BaseChange

/-!
# Coefficient extension of cohomology theories
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R : Type} [Field K] [Field R] (T : HTheory K R)
variable (S : Type) [Field S] [Algebra R S]

/-- Scalar extension, via `GAlg.baseChange`. With this definition,
the usual lemmas and induction principle involving `GAlg.inc` are
intended to be readily usable. -/
abbrev baseChange : HTheory K S where
  H X := (T.H X).baseChange S
  pull f := (T.pull f).baseChange S
  pull_id X := by simp [T.pull_id]
  pull_comp f g := by simp [T.pull_comp]
  c X := ((T.H X).inc S).comp (T.c X)

variable {X Y : Over (spec K)} {i : ℕ}

@[simp] lemma baseChange_pull_inc (f : X ⟶ Y) (x : T.H Y i) :
    (T.baseChange S).pull f i ((T.H Y).inc S x) =
      (T.H X).inc S (T.pull f i x) :=
  (T.pull f).baseChange_inc ..

lemma baseChange_c (X : Over (spec K)) (l : Pic X.left) :
    (T.baseChange S).c X l = (T.H X).inc S (T.c X l) :=
  rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
