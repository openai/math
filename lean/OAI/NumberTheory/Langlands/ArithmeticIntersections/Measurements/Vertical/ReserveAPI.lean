module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Core
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-!
# Component licensing law

The interface used to prove VerticalSystem.TestableAPI.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {X H : Type}

/-- Polynomial evaluated at signals and parameters. -/
def run (z : X → Signal p L) (P : Poly p (X ⊕ H)) (u : H → QpBar p) : Signal p L :=
  MvPolynomial.aeval (Sum.elim z (fun j => algebraMap _ _ (u j))) P

/-- Compatibility of a reserve with polynomial gate tests at time 0. -/
structure Funded (c : LocalScene p N) (R : Template.Reserve c.frame c.reader) : Prop where
  law : R.Law
  test {L X H α : Type} [Finite L] [Finite X] [Finite H]
    (cash : Probe c.D.data L)
    {K : Kit c.s p N L} (hK : K.Good)
    {z : X → Signal p L} (hz : ∀ j, K.Live 0 (z j))
    (P : Poly p (X ⊕ H)) (b : ℝ) (u : α → H → QpBar p) :
    R.Testable (Set.range fun j i y => y = u i j) (fun i =>
      total c cash (K.add (full c.frame (0,0) (run z P (u i)) b)) .one)

class FundingAPI : Prop where
  funded {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] (c : LocalScene p N) :
    ∃ R, Funded c R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
