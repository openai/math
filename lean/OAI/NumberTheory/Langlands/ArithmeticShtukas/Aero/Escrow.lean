module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Wage.Mandate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Trim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate

/-!
# Velocity wallet ABI
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission Filter

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}] {s : Street g K L}
variable {q p : Pole g K}

namespace Pilot

/-- Moving charge. -/
abbrev due (a : Pilot q p) (b : Spark g) (e : Estate s) :=
  a.toll b (s.r _ p.good) (e.a _ p.good)

/-- Funded for the moving-charge test. -/
abbrev Paid (a : Pilot q p) (b : Spark g) (e : Estate s) (c : Multiplier)
    (h : ℚ) (n : ℕ) (i : s.R.Pad mainU) (N : ℝ) :=
  (s.R.hub s.D b.face i).Funds (fare b.face h n) N (a.due b e c i)

/-- At a broadcasting pilot: funding its moving test entitles
a mandate. -/
structure Benefit (a : Pilot q p) (b : Spark g) (e : Estate s)
    (y x : Wage s.D s.R) (d : Dial) (h : ℚ) (N M : ℝ) : Prop where
  gain : a.gain ≤ 2
  claim : ∀ (n : ℕ), 0 < n → ∀ {i}, a.Pad b s.R i →
    a.Paid b e x.c h n i N →
    Wage.Mandate y x b d h n M a i (a.gain • a.due b e x.c i)

end Pilot

/-- If test forms can be made, arrange a broadcast with them.
`y` is the wage used for the fixed pole, `x` for moving poles. -/
def Escrow (e : Estate s) (y x : Wage s.D s.R) : Prop :=
  ∀ {b : Spark g} {d : Dial} {h : ℚ}, b.Short → 0 < h →
  Test (y.dues h) (x.dues h) b d →
  ∀ (q : Pole g K) (N : ℝ), 0 < N →
    ∃ M : ℝ, 0 < M ∧ ∃ (I : Type) (U : UFrame I), U.CI ∧
      ∀ (p : Pole g K), q.d.p ≠ p.d.p →
        ∃ w : Tour q p I, w.Good U b ∧
          ∀ᶠ i in U.f, (w.pilot i).Benefit b e y x d h N M

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
