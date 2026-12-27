module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Field

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common

variable (E : AV ℚ)

/-- E over H. -/
noncomputable abbrev cabin := E.bc (algebraMap ℚ H)

/-- No torsion or new points. -/
structure Calm : Prop where
  free : IsAddTorsionFree (E.pts H)
  stable : Function.Bijective (E.extend ℚ H)

variable [NumberField H] [Places H]

/-- The Sha order for F₁/H and accompanying calculations. -/
structure Ceiling (h : ℝ) : Prop extends Calm E where
  sha_finite : Finite (cabin E).Sha
  sha_eq : Nat.card (cabin E).Sha = 16
  rank : (cabin E).rank = 1
  tors : (cabin E).torsCount = 1
  dual_tors : (cabin E).dual.torsCount = 1
  regulator : (cabin E).regulator = 5 * h
  leading : HasLead (cabin E).euler.L 1 (80 * (E.period : ℂ)^5 * h / 121)
  period : (cabin E).period = E.period ^ 5 / 121
  tamagawa : ∀ v, (cabin E).tamagawa v = 1

theorem Ceiling.sha_le {E : AV ℚ} {h : ℝ} (c : Ceiling E h) :
    Nat.card (cabin E).Sha ≤ 16 := c.sha_eq.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
