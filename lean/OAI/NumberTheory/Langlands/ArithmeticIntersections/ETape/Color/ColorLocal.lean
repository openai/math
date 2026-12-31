module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross

/-!
# Color locality at an unramified prime
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace ETape.Color

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
variable {F : GField} (c : t.Color F)

abbrev spCell (p : Nat.Primes) (B : Box L) (w a b : ℝ) (s : Set F.G) :=
  P.sp p a b (t.S B w) (c.cell B w s)

/-- Dual to `Tape.Label.LocalAt`. Crossings take colors in `s` into the preimage
under the right action, up to evaluated length zero. -/
structure LocalAt (p : Nat.Primes) (h : P.Eval p → F.G) : Prop where
  spans (B w) {a b} (s) : a ≤ b →
    c.spCell p B w a b s ⊔ c.spCell p B w a b sᶜ = ⊤
  cross {j B C} (w) {a b} (s) (e : P.Eval p) :
    Cross p j B C a b →
      let X := (t.cross p B C w a b).push (c.spCell p C w a b s)
      let Y := c.spCell p B w a b ((· * h e ^ j) ⁻¹' s)
      e.len (X ⊔ Y).obj = e.len Y.obj

end ETape.Color

end OAI.NumberTheory.Langlands.ArithmeticIntersections
