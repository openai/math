module

public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# Scales of the ribbon construction

Powers of `H`, from the frequencies of
interest all the way down to a very slow shutter. For the margins used by the
inner solver see `Ribbon.GoodSpan` (in `Tube.Span`); the inputs satisfy them
by `Ep.Tariff.span`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price

variable [Epoch]
open Epoch

def σX := tiny 19_000_000
def σI := tiny 100_000_000
def σ0 := tiny 110_000_000
def dB := tiny 120_000_000
def dr := tiny 130_000_000

/-- Exterior slow cap. -/
def RX : ℋ ℝ := H.val ^ σX
/-- Interior slow cap. -/
def RI : ℋ ℝ := H.val ^ σI
/-- Base ribbon cap. -/
def R0 : ℋ ℝ := H.val ^ σ0
/-- `B`, diffraction factor (`B` itself reserved for an optical length). -/
def diffB : ℋ ℝ := H.val ^ dB
/-- Shutter width r. -/
def shutter : ℋ ℝ := H.val ^ (-dr)
/-- Waist scale ℓ at ribbon price h. -/
def waist [Cur] (h : ℝ) : ℝ := H.val ^ (-h)

attribute [price_unfold] RX RI R0 diffB shutter waist

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
