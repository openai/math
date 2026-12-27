module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Series

/-!
# Window map on series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM

variable {C : Type*} [Category* C] [Abelian C] {X : C}
  {G : Grid (End X)} {P : G.Pair}
  {J : Type} {s : J → ℝ} (V : ∀ j, Slot P (s j))

/-- Input restricted to total exponents ≥ `a`, written out in the
default representatives on the given slots; then cut at total exponent < `b`. -/
def imageWindow (a b : ℝ) : Series Bool X →ₗ[R C] (J → Series Bool X) :=
  LinearMap.pi fun j =>
    (1 - P.high b).act ∘ₗ (V j).rep.act ∘ₗ (P.high a).act

lemma imageWindow_apply (a b : ℝ) (x : Series Bool X) (j : J) :
    imageWindow V a b x j = (1 - P.high b).act ((V j).rep.act ((P.high a).act x)) :=
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
