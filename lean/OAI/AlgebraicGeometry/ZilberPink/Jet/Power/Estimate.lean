module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.FieldEstimate
import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Iteration
import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Constants
import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Slots

/-!
# TransverseEstimate theorem
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

end PowerFrame
open PowerFrame

theorem refraction : ∀ᵂ M, ∀ [BandRules M] [AutWorld M], TransverseEstimate M := by
  eventually M =>
  intro _ _
  apply Rooms.refraction
  intro X H f F k G y P s c
  exact {
    nib := fun h => (‡writing s h).2
    raise := ‡raise s c
    attach := ‡attach s c
    draft := ‡draft s c
  }

end OAI.AlgebraicGeometry.ZilberPink.Jet
