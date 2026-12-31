module

public import OAI.NumberTheory.Langlands.FinLaw.TV
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# Finite laws: simplex and compactness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FinLaw

set_option linter.deprecated false in
/-- On a finite type, finite laws are the ordinary simplex.

The target is Mathlib’s simplex of functions. Keeping `stdSimplex` here
lets callers evaluate the image at a coordinate and use the simplex’s
instances, including compactness. Mathlib’s suggested replacement
`Convexity.StdSimplex` would change the target type. -/
def homeomorphSimplex (α : Type*) [Fintype α] :
    FinLaw α ≃ₜ stdSimplex ℝ α where
  toFun p := ⟨p, p.nonneg, p.sum_one_univ⟩
  invFun x := ofFintype x.1 x.2.1 x.2.2
  left_inv _ := ext (fun _ => rfl)
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi (fun x => continuous_mass continuous_id x)).subtype_mk _
  continuous_invFun :=
    continuous_iff.mpr fun x => (continuous_apply x).comp continuous_subtype_val

instance {α : Type*} [Finite α] : CompactSpace (FinLaw α) :=
  letI := Fintype.ofFinite α
  (homeomorphSimplex α).symm.compactSpace

end OAI.NumberTheory.Langlands.FinLaw
