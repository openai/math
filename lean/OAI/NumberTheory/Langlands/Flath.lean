module

public import OAI.NumberTheory.Langlands.HilbDual.Loc

/-!
# Flath factorization (API)

For an irreducible unitary representation `π` of adelic GL (a `HilbDual`), the local
constituents `π.loc` are defined in `Loc`, without assuming the results here.
Flath factorization asserts that `π` is determined by these constituents, and is the
restricted tensor product of the `π.loc v`. For the latter, we specify a family of
pure vectors `p.pure` with the Gram and action formulas. Their span is automatically dense.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- All tuples of local vectors. -/
abbrev AutoFamily.Vectors (A : AutoFamily F n) :=
  ∀ v, (A v).rep

/-- Factorization data for `π`. Outside the restricted product (tuples eventually
equal to `base` in the cofinite filter, i.e. agreeing up to finitely many exceptions),
the pure tensor is extended by zero, still multilinear and equivariant.

We don't ask that `base` be locally smooth everywhere. -/
structure FlathData (π : HilbDual (MGL n (Adele F))) where
  base : π.loc.Vectors
  norm_base (v) : ‖base v‖ = 1
  eventually_base : ∀ᶠ v in cofinite, base v ∈ (π.loc v).rep.fixed (MGL.maxK n v.Comp)
  pure : MultilinearMap ℂ (fun v => (π.loc v).rep) π.rep
  pure_bad {x : π.loc.Vectors} (h : ¬ ∀ᶠ v in cofinite, x v = base v) : pure x = 0
  inner_pure {x y : π.loc.Vectors} (hx : ∀ᶠ v in cofinite, x v = base v)
    (hy : ∀ᶠ v in cofinite, y v = base v) :
    ⟪pure x, pure y⟫_ℂ = ∏ᶠ v, ⟪x v, y v⟫_ℂ
  ρ_pure (g) (x : π.loc.Vectors) :
    π.rep.ρ g (pure x) = pure (fun v => (π.loc v).rep.ρ (MGL.eval v g) (x v))

/-- In the restricted product. -/
def FlathData.Good {π : HilbDual (MGL n (Adele F))} (p : FlathData π)
    (x : π.loc.Vectors) : Prop :=
  ∀ᶠ v in cofinite, x v = p.base v

/-- Flath factorization. -/
class HasFlath : Prop where
  data {F : Type} [Field F] [NumberField F] {n : ℕ}
    (π : HilbDual (MGL n (Adele F))) : Nonempty (FlathData π)
  injective_loc {F : Type} [Field F] [NumberField F] {n : ℕ} :
    Function.Injective (HilbDual.loc (F := F) (n := n))

theorem HilbDual.eq_of_loc [HasFlath] {π σ : HilbDual (MGL n (Adele F))}
    (h : ∀ v, π.loc v = σ.loc v) : π = σ :=
  HasFlath.injective_loc (funext h)

end OAI.NumberTheory.Langlands
