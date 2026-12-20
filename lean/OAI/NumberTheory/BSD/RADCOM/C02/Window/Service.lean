module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.Stable

/-!
# Preservation through the Gaussian lift
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

class WindowsService : Prop where
  stable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}] {P : Type} {ν : P → ℝ} :
    Stable (ν := ν) (fun S => S.Windows)
  finishable [ResetAPI] {P : Type} {ν : P → ℝ} :
    Finishable (ν := ν) (fun S => S.Windows) Stage.Refined

end OAI.NumberTheory.BSD.RADCOM.C02
