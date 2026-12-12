module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Symbol
public import OAI.AlgebraicGeometry.ZilberPink.Transport.RegularSamples
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DyadicCost
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast

/-! External dyadic matrix of a regular sample. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Availability PeriodBounds MarkedSystems FormalFlags FlagInterpolation

abbrev sailZ [M : World] [Arith M] [TwoAdic M] {i : Type} [Fintype i] [DecidableEq i]
    [FrameIx i] (x : Sm (ixOf i)) := asGL ℤ_[2] i ✧x.moveZ

lemma sailMove_regular : ∀ᵂ M, ∀ [TwoAdic M] (i : Type) [Fintype i] [DecidableEq i]
    [FrameIx i] (x : Sm (ixOf i)), ☆x.Regular →
    sailMove (i := i) x = dyGL (sailZ x) ∧ Both Limited (sailMove (i := i) x) := by
  eventually M =>
  intro _ i _ _ _ x h
  have e : sailMove (i := i) x = dyGL (sailZ x) := by
    unfold sailMove dyGL dyMap sailZ
    lin_transfer [h]
    exact fun h => h.move.symm
  exact ⟨e, e.symm ▸ dy_both _⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
