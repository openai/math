module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Sector
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs

/-!
# Endpoints for the high digit

Conditions at endpoints use the open sector of the output interval. Endpoints are defined
on all of `Momentum`, avoiding a reduction to finite points in the tag test itself.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

/-- The horizontal strip on which the adjustment is carried out per packet. -/
def Momentum.ClockHoriz (P : Momentum) : Prop :=
  ((0.9 : ℝ) : EReal) ≤ P.s ∧ P.s ≤ ((1.1 : ℝ) : EReal)

theorem Momentum.clockHoriz_of {p : Plane} :
    (Momentum.of p).ClockHoriz ↔ 0.9 ≤ p 0 ∧ p 0 ≤ 1.1 := by
  simp [ClockHoriz, s, coord, of, evalMomentum, EuclideanSpace.inner_single_left]

namespace ClockSector

/-- Sector interior on `Momentum`, used with a positive horizontal bound. -/
def core (I : ClockSector) (P : Momentum) : Prop :=
  ((0 : ℝ) : EReal) < P.coord !₂[-I.lo, 1] ∧ P.coord !₂[-I.hi, 1] < ((0 : ℝ) : EReal)

/-- Endpoints in the open sector. -/
def Endpoint (I : ClockSector) (P : Momentum) : Prop :=
  P.ClockHoriz ∧ I.core P

theorem core_of {p : Plane} {I : ClockSector} (h : 0 < p 0) :
    I.core (Momentum.of p) ↔ I.interior p := by
  simp only [core, Momentum.coord, Momentum.of, evalMomentum, EReal.coe_lt_coe_iff]
  simp [interior, PiLp.inner_apply, Fin.sum_univ_two, h, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem endpoint_of {p : Plane} {I : ClockSector} :
    I.Endpoint (Momentum.of p) ↔
      (0.9 ≤ p 0 ∧ p 0 ≤ 1.1) ∧ I.interior p := by
  rw [Endpoint, Momentum.clockHoriz_of]
  exact and_congr_right fun h => core_of (lt_of_lt_of_le (by norm_num) h.1)

end ClockSector

end OAI.NumberTheory.ExtendedRiemannHypothesis
