module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Digit
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Ops
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs

/-!
Loop restricted to finite band (cf. PeriodBounds.FullBand.BandAverages).

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds

variable {a : Arena} {t : Therm} {i : Type} [Finite i]

open Classical in
def loopRestrict (j : DigitBand i) (u : C(Circle, StateSpace a t i)) : C(Circle, a (Labels j)) :=
  let f := fun z => (u z).restrict j
  if h : Continuous f then ⟨f,h⟩ else ContinuousMap.const _ (f 1)

lemma loopRestrict_apply [a.FlagInterpolation] [a.Fold] (j : DigitBand i) (u : C(Circle, StateSpace a t i)) (z) :
    loopRestrict j u z = (u z).restrict j := by
  simp only [loopRestrict]
  rw [dite_eq_left]
  · rfl
  · exact (StateSpace.lipschitz_restrict _).continuous.comp u.continuous

end OAI.AlgebraicGeometry.ZilberPink.Grid
