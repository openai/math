module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Loc

/-!
# Period axioms on the tape
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
open H

variable {A : Arith} [Shifts A]

class Good (T : Tape A) : Prop extends T.Base where
  periods : ∃ r, ∀ w > 0, Period r Set.univ w (cutTests _) (T.cut w)

variable (T : Tape A) [T.Good]

/-- Constants in the cost bounds. -/
def rates : Option Level → ℝ := Classical.choose (Good.periods (T := T))

theorem period {w : ℝ} (hw : 0 < w) :
    Period T.rates Set.univ w (cutTests _) (T.cut w) :=
  (Good.periods (T := T)).choose_spec _ hw

private theorem allowed (t : Tint) : t.Allowed Set.univ := by cases t <;> trivial

theorem cost_bound (B : FreqBox) (t : Tint) {w} (hw : B.μ ≤ w) :
    -cutDeg (T.cut w (B.pole t)) ≤ B.bound t T.rates w :=
  ((T.period (B.μ_pos.trans_le hw)).cost B t hw (allowed t)).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
