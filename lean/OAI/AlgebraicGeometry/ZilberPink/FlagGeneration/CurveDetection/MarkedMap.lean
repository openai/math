module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Choice of marking for a morphism
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {S T : Hall}

def passage (f : Hom S T) : {p : Pass S T // p.toHom = f} :=
  ⟨_,f.exists_pass.choose_spec⟩

@[expose] def pass (f : Hom S T) : Pass S T where
  toHom := f
  lift := (passage f).val.lift
  loc_lift t :=
    ((passage f).val.loc_lift t).trans
      (congrArg (fun g => g.pt (S.loc t)) (passage f).prop)
