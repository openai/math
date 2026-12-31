module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Compare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Dense
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs

/-!
# Signal interface for transfer comparisons

Known on bounded inputs. There is a distinguished class for which the
signal faithfully preserves laws up to common multiplier; we say these
inputs are paired to their signal.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable (L M : Type) [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]

structure Receiver where
  pair : ScorePair L M
  sig : Score L → Score M
  matches_sig {x y} : pair.rel x y → y = sig x
  dense (d : L → EReal) : pair.Dense d
  tests {p} : Score.Bounded p → pair.Tests p (sig p)
  mean_le {p} : Score.Bounded p → (sig p).mean ≤ pair.ratio * p.mean

namespace Receiver

open ScorePair Search

variable {L M}

def Clear (R : Receiver L M) (x : Score L) : Prop := R.pair.rel x (R.sig x)

/-- Trial transfer for a degree, also tested after adding
any generic charge. -/
def Pulses (R : Receiver L M) (D : Degree L) (e : M → EReal) : Prop :=
  ∀ f : Score L, f.Bounded → Trial e (fee (R.sig f)) (R.sig (D + f.degree).hn)

end Receiver
end OAI.NumberTheory.Langlands.ArithmeticIntersections
