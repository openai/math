module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.RegularSamples
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Digit
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.PolarizedVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates

/-! Raw Hodge assignment and common-band state (in home coordinates),
using release assignment, as e.g. `HodgeBounds.deposit`. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Grid OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel PeriodBounds
open Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

def reduceP (R : Region) : GL n ℤ_[2] →* GL n (Word R) :=
  GeneralLinearGroup.map (PadicInt.toZModPow R.len)

def renameP (R : Region) (g : GL n ℤ_[2]) :
    DigitWindows.CTag n R ≃+ DigitWindows.CTag n R :=
  DigitWindows.ccontraAdd _ (reduceP R g)

namespace Smooth
variable {a : Arena} {t : Therm}

def roll (x : Smooth n) (W : ℤ → ComplexState a t Unit) : ComplexState a t n :=
  Vec.assign x.B W x.F

def rawSong (x : Smooth n) (W : ℤ → ComplexState a t Unit) (R : Region) :
    a (DigitWindows.CTag n R) :=
  Circuit.run (renameP R (x.moveZ)⁻¹).toEquiv ((x.roll W).restrict (R.all _))

end Smooth
end OAI.AlgebraicGeometry.ZilberPink.Transport
