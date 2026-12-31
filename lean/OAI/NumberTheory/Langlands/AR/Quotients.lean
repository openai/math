module

public import OAI.NumberTheory.Langlands.AR.Defs

/-!
# Existence of neutral subobjects and quotients
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AR
open scoped Ac
variable {I : Type} {n : I → ℝ} (R : AR n)

/-- Quotients by degree-zero cuts exist. -/
def HasQuotients : Prop :=
  ∀ (X : R.C) U, R.d X U = 0 → ∃ (Y : R.C) (f : Mor X Y),
    (R.gen.map f).Epic ∧ (R.gen.map f).ker = U ∧
    ∀ {Z} (g : Mor X Z), U ≤ (R.gen.map g).ker → ∃ p, f ≫ₐ p = g

/-- Degree-zero cuts can be realized as rows. -/
def HasSubs : Prop :=
  ∀ (X : R.C) U, R.d X U = 0 → ∃ (Y : R.C) (f : Mor Y X),
    (R.gen.map f).Monic ∧ (R.gen.map f).range = U ∧
    ∀ {Z} (g : Mor Z X), (R.gen.map g).range ≤ U → ∃ i, i ≫ₐ f = g

end OAI.NumberTheory.Langlands.AR
