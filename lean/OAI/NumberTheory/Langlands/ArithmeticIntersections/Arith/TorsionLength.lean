module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormComponent

/-!
# Poles with respect to alternate torsion length

These needn't define a metric (separation may fail).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {P Q : R.G}

/-- Torsion length. Values away from torsion objects irrelevant. -/
structure TorsionLength (R : Arith) where
  toFun : R.C → ℝ
  nonneg (X : R.C) [IsTorsion X] : 0 ≤ toFun X
  add {X Y Z : R.C} [IsTorsion Y] {f : Mor X Y} {g : Mor Y Z} :
    ShortExactA f g → toFun Y = toFun X + toFun Z
  tensor (X T : R.C) [IsBundle X] [IsTorsion T] :
    toFun (X ⊗ₒ T) = R.rk X * toFun T

namespace TorsionLength

instance : CoeFun (TorsionLength R) fun _ => R.C → ℝ := ⟨toFun⟩

variable (ℓ : TorsionLength R)

/-- Pole with respect to torsion length. Infinite when graph irrational. -/
def pole (L : Form P) (M : Form Q) (f : Mor P Q) : ENNReal :=
  if L.pole M f < ⊤ then ENNReal.ofReal (ℓ (L.rep.domain M.rep f).quot) else ⊤

/-- Relative degree, meaningful for forms at finite distance. -/
def delta (L M : Form P) : ℝ :=
  (ℓ.pole L M (aid P)).toReal - (ℓ.pole M L (aid P)).toReal

/-- Degree relative to the distinguished form. -/
def deg {L : Form P} (X : L.Component) : ℝ :=
  ℓ.delta X L

end TorsionLength
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
