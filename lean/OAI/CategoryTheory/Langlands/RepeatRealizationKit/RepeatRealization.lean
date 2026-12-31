module

public import OAI.NumberTheory.Langlands.RealizesBL
public import OAI.NumberTheory.Langlands.UFrame.RepeatExact

/-!
# Single-repeat realization kit

For BL approximants the single-limit construction has realization,
at any law; interface states the dirac case.
-/

public section
namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

universe u
open MeasureTheory

class RepeatRealizationKit : Prop where
  real_at {ι : Type} (U : UFrame ι) [U.CI] [GenericSeed.{u}] [Serre.Available.{u}] {C : Ac.{u}} [Abel C] [TauDepth C]
    [Measured C] [LocalCore C] (e : Eval C) :
    (U.localExact_repeatMap (Measure.dirac e)).RealizesBL

theorem RepeatRealizationKit.real [RepeatRealizationKit.{u}]
    [GenericSeed.{u}] [Serre.Available.{u}] {C : Ac.{u}} [Abel C] [TauDepth C]
    [Measured C] [LocalCore C] (e : Eval C) :
    (UFrame.omega.localExact_repeatMap (Measure.dirac e)).RealizesBL :=
  real_at UFrame.omega e

end OAI.CategoryTheory.Langlands
