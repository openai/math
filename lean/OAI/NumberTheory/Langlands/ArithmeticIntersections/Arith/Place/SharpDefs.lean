module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-! Sharp isogenies (definitions). Apply on arrows of bundles. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {X Y : R.C} (v : R.Place)

/-- Degree (not length) of the kernel after reduction on the indicated window. -/
def kerDeg (a b : ℝ) (f : Mor X Y) : ℝ :=
  R.deg ((v.reduce a b).map f).ker.obj

/-- Sharpness of an isogeny: all loss accounted for at this place (up to
arbitrarily small error). -/
structure Sharp (f : Mor X Y) : Prop where
  generic : (R.η.map f).IsIso
  approx : ∀ ε > 0, ∃ a b : ℝ, a ≤ b ∧ R.deg Y - R.deg X < v.kerDeg a b f + ε

/-- Zero through duration `d`. -/
def VanishesTo (f : Mor X Y) (d : ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → b-a ≤ d → (v.reduce a b).map f = 0

/-- Reduction accounts for the entire loss through duration `d` (for an isogeny).
Here `d ≥ 0`. -/
def CapturesLoss (f : Mor X Y) (d : ℝ) : Prop :=
  v.kerDeg 0 d f = R.deg Y - R.deg X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
