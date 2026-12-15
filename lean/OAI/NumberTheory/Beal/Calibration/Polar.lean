module

public import OAI.NumberTheory.Beal.Calibration.MoveBounds
public import OAI.NumberTheory.Beal.Calibration.Calibrated

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
open WindowPrice

/-- Price of an unmarked move (retaining older marks) including a reserve,
minus capacity budget for that reserve. -/
def State.resNet {s : Input K} {q : ℕ} {A : Type} [Fintype A]
    (S : State s q A) (C : TestPrice K) (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  S.cost C (S.oldMarks + S.taps a + S.reserve a m H) - S.resCost a m H

def Polar (s : Input K) (C : TestPrice K) : Prop :=
  ∀ {q : ℕ} [NeZero q] {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A) (U t : ℝ) (T : Trans s) (m M : ℕ) (H : ℝ),
    0 ≤ t → t ≤ U → (∀ x, S.d x + U ≤ H) → M ≠ 0 → m * T.N ∣ M →
    2 * S.resNet C .idle M H + (U-t) * 2 * Module.finrank ℚ K * log T.N ≤
      S.resNet C (.pure s U t) m H + S.cost C (S.oldMarks + S.taps (.neg s U t T))

end OAI.NumberTheory.Beal.Calibration
