module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.PolarizedVariation

/-!
Geometry cost for gardens.
Compare *Arithmetic estimates* Stride; here use the PathArms dense induction on the mark
space directly.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι]
variable {B : BoundaryPair E ι}

namespace BoundaryPair

abbrev z (B : BoundaryPair E ι) (x : B.U.Mark) := B.open.coord (B.U.loc x)

def Step (B : BoundaryPair E ι) (x y : B.U.Mark) : Prop :=
  ∃ f : ℂ → B.U.Mark, ContinuousOn f (Metric.ball 0 16) ∧ f 0 = x ∧ f 1 = y ∧
    ∀ w ∈ Metric.ball 0 16, B.z (f w) = B.z x + w • (B.z y - B.z x)

end BoundaryPair

namespace VariationBase
variable (G : VariationBase B)

def Cheap (x : B.U.Mark) (k : ℕ) : Prop :=
  B.z x = B.z G.cp ∨
    ∀ i, ∃ a b : ℚ, B.z x i = a + b * Complex.I ∧
      a.num.natAbs + a.den + b.num.natAbs + b.den ≤ k

/-- Composable tours with a length/cost bound. -/
inductive ReturnPath : B.U.Mark → B.U.Mark → ℕ → Prop
  | step {x y m n} : G.Cheap x m → G.Cheap y n → B.Step x y → ReturnPath x y (m+n)
  | trans {x y z m n} : ReturnPath x y m → ReturnPath y z n → ReturnPath x z (m+n+1)

abbrev finish (p : Path.Homotopic.Quotient (B.U.loc G.cp) (B.U.loc G.cp)) : B.U.Mark :=
  B.U.covering.monodromy p ⟨G.cp, rfl⟩

def Budget (k : ℕ) : Prop :=
  ∀ p ∈ G.loops, ∃ j ≤ k, G.ReturnPath G.cp (G.finish p) j

/-- Native geometry cost. The geometry of a garden and
shuttle steps for its generators will be controlled when this is standard. -/
def cost : ℕ :=
  Nat.card ι + B.poly.totalDegree + G.loops.card + Classical.epsilon G.Budget

end VariationBase
end OAI.AlgebraicGeometry.ZilberPink.Transport
