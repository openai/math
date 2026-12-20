module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Uniform linear lifts

A linear lift through f, on the entire target space. The handling
of elements outside the range (linear projection to the range)
depends only on the range itself. This makes some formulas nicer,
e.g. comparison of decodings on isomorphic lines even on bad inputs.
-/

noncomputable section
public section

namespace OAI.NumberTheory.BSD.AG.MarkLift

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def project (M : Submodule K W) : W →ₗ[K] W :=
  M.subtype ∘ₗ M.subtype.leftInverse

theorem project_mem (M : Submodule K W) (w : W) : project M w ∈ M :=
  (M.subtype.leftInverse w).property

theorem project_of_mem {M : Submodule K W} {w : W} (hw : w ∈ M) :
    project M w = w :=
  congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj M.ker_subtype ⟨w, hw⟩)

/-- A generalized inverse of f. -/
def back (f : V →ₗ[K] W) : W →ₗ[K] V :=
  (f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict).choose ∘ₗ
    (LinearMap.range f).subtype.leftInverse

theorem apply_back (f : V →ₗ[K] W) (w : W) :
    f (back f w) = project (LinearMap.range f) w :=
  congrArg Subtype.val <|
    LinearMap.ext_iff.mp
      (f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict).choose_spec
      ((LinearMap.range f).subtype.leftInverse w)

end OAI.NumberTheory.BSD.AG.MarkLift
