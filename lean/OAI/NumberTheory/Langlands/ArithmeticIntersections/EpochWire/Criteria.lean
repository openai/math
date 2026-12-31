module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

/-!
# Good epoch wires

The criteria on a single input wire.
`EpochWire.Good` does **not** include validity or horizon of the motion;
those are additional inputs for building epochs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory Packet

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace EpochWire

/-- Bin mask at separation `n`. Bins use **inverse** shifts. -/
def mask (m : PrimeMotion P G) (b : Cell G) (n : ℝ) (p : Nat.Primes) :
    Set (P.place p).Eval :=
  {ω | (Multiplicative.ofAdd (logPrime p - n), m.h p ω)⁻¹ ∈ b.set}

/-- Directed gap observed on one prime and mask. -/
def gap (P : PrimePlaces R) (p : Nat.Primes) (S : Set (P.place p).Eval)
    (depth : ℝ) (B : R.Bundle) (X Y : B.Cut) : ℝ :=
  let X' := (P.spec p).sp 0 depth B X
  let Y' := (P.spec p).sp 0 depth B Y
  ∫ ω in S, ω.len (X' ⊔ Y').obj - ω.len Y'.obj ∂(P.place p).law

/-- Uniform return budget for a pair of cut families
(at separation `n`, late placement `t`). -/
def Budget (Q : EpochWire R G) (m : PrimeMotion P G)
    (b : Cell G) (d : ℝ) (X Y : ℝ → ℝ → Q.bundle.Cut) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℝ in atTop, ∀ p ∈ m.retained, ∀ t : ℝ,
    gap P p (mask m b n p) (d * (Real.exp t * deltaPrime p)) Q.bundle (X n t) (Y n t)
      ≤ C * Real.exp (t - n)

/-- Matched-cell crossings. Uniform also in the late placement `t`. -/
def Close (Q : EpochWire R G) (m : PrimeMotion P G) : Prop :=
  ∀ M : ℝ, ∃ adm : Cell G → Prop, Cell.Fine adm ∧
    ∀ x y : Strip G, x.age ≤ M → y.age ≤ M → adm x.cell → adm y.cell →
    ∀ (b : Cell G) (d : ℝ), 0 < d →
      let early := fun n t => Q.shift (t - n) x.profile
      let late := fun (_ : ℝ) t => Q.shift t y.profile
      (MatchEarly x y b d → Q.Budget m b d early late) ∧
      (MatchLate y x b d → Q.Budget m b d late early)

/-- All single-wire criteria. -/
structure Good (Q : EpochWire R G) (m : PrimeMotion P G) (w : ℝ) : Prop extends Q.Ready w where
  close : Q.Close m

end EpochWire
end OAI.NumberTheory.Langlands.ArithmeticIntersections
