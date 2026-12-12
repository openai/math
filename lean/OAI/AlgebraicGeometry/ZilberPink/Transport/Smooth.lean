module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.PolarizedVariation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.PairedFrames

/-! Operations per Generation and Availability constructions. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Smooth
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.Spec Groups PeriodBounds.MarkedSystems.FormalFlags

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable (n) in
def unit : Smooth n :=
  ⟨ModuleFlag.jump 0, Pairing.unit n, 1⟩

def sum (x : Smooth n) (y : Smooth m) : Smooth (n ⊕ m) :=
  ⟨ModuleFlag.plus x.F y.F, x.B.sum y.B, glSum (x.m, y.m)⟩

def tensor (x : Smooth n) (y : Smooth m) : Smooth (n × m) :=
  ⟨ModuleFlag.tensor x.F y.F, x.B.tensor y.B, glTens (x.m, y.m)⟩

def dual (x : Smooth n) : Smooth n :=
  ⟨FlagGeneration.dualF x.F, x.B.dual, glDual x.m⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Smooth
