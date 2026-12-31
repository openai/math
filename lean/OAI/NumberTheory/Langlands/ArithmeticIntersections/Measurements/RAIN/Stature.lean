module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Amir

/-!
# Width allowance in the scene

The sum bound must not deteriorate when backgrounds are tensor-powered.
This assumption is to be discharged with a Literal bridge to scene prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

variable (c : LocalScene p N)

/-- Repeated tensor cash background with independent labels; allowing
relabeling makes the tensor-shaped amplifier flexible. -/
inductive Revenue {L : Type} [Finite L] (a : Probe c.D.data L) :
    ∀ {M : Type} [Finite M], Probe c.D.data M → Prop
  | single : Revenue a a
  | pull {M K} [Finite M] [Finite K] {x : Probe c.D.data M}
    (h : Revenue a x) (f : K → M) : Revenue a (x.pull f)
  | multiply {M} [Finite M] {x y : Probe c.D.data M} (h : Revenue a x) (k : Revenue a y) :
    Revenue a (x * y)

/-- Width allowance for a scene. -/
def Stature : Prop :=
  ∀ {L : Type} [Finite L] (p : c.D.data.Fam L) (W : Finset (Book N)),
    ∃ C, ∀ {M : Type} [Finite M] (x : Probe c.D.data M),
      Revenue c (.atom p) x → Allowance c W C x

/-- Discharge with a bridge. -/
class StatureAPI : Prop where
  discharge {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N]
    (c : LocalScene p N) {I}
    (b : Bridge c.D c.budget I c.reader)
    (i : Compatible c.D.toPrice c.good c.budget I) :
    Stature c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
