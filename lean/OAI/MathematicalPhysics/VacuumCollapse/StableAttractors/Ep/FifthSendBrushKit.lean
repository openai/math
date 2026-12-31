module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendBrush
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRaster
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds

/-!
# Mixed estimates for proper fields

On the printing cell, computing at a spot with one atom per beam.
Deals with the proper cancellation and the first, coarse
demodulation estimate in Send.7. The equations themselves can be
extracted as for any sufficiently small inputs to the beam.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

variable [Epoch]

section

variable [Cur]

/-- Realized displacement, in Eulerian coordinates. -/
def brushWave (v : Low) (s : Spot) (n : ℤ) (sign : Bool)
    (r : Finset BrushSlot) : CTenF :=
  let p := brushPage v s n sign r
  (p .bound).low + (p .act).wave

/-- Phase convention for mixed coefficients. Argument in centered
printing coordinates. Uses both the carrier and each linear atom
phase. -/
def brushPhase (c : Tint) (s : Spot) (A : Bool → FlashAtom)
    (sign : Bool) (r : Finset BrushSlot) (x : X 4) : ℝ :=
  ∑ i ∈ r,
    let y := printY (s.loom.beam i.1) x
    let u := K.val * y 2 + if i.2 then (A i.1).phase c (s.fastDir i.1) y else 0
    if brushPos sign i then u else -u

def brushAmp (c : Tint) (s : Spot) (A : Bool → FlashAtom)
    (v : Low) (n : ℤ) (sign : Bool) (r : Finset BrushSlot) (x : X 4) : ER.Ten ℂ :=
  Complex.exp (Complex.I * ((-brushPhase c s A sign r x : ℝ) : ℂ)) •
    brushWave v s n sign r (fromPrint c.sender n x)

end

/-- Proper cancellation and demodulation at the one-atom test. -/
structure BrushLaw (c : Tint) (s : ℋ Spot) (A : ℋ (Bool → FlashAtom))
    (v : ℋ Low) (n : ℋ ℤ) (sign : ℋ Bool) : Prop where
  ok : Ev (brushCell s n).Ok
  duration : Cell.duration (brushCell s n) = 0
  lf : BeamLF 0.051 v.lf
  slot (b : Bool) :
    Ev ((s.loom.beam b).gate ∈ (brushCell s n).inputs ∧
        (brushCell s n).port (s.loom.beam b).gate = (s.loom.beam b).port)
  fed (i : BrushSlot) : Fed (brushCell s n).inputs 0.051 80 (brushFeed v s n sign i)
  rapid (i : BrushSlot) :
    K.Rapid (0.051 - a) 80 (brushUnit • brushFlash v s n i)

  patch (x : ℋ (X 4)) (hx : K.Bd (-0.8 * l) x) :
    (Cell.view (brushCell s n)).has (fromPrint c.sender n x)

  proper (r : Finset BrushSlot) (hr : r ≠ ∅) (ht : r ≠ Finset.univ) :
    (Cell.view (brushCell s n)).Null (brushPage v s n sign r .rem).low

  neutral :
    (Cell.view (brushCell s n)).Null (brushPage v s n sign Finset.univ .act).wave

  top (isD : Bool) :
    (Cell.view (brushCell s n)).Null
      ((brushPage v s n sign Finset.univ (brushTag isD)).low - gleamField isD v s n sign)

  coarse (r : Finset BrushSlot) (x : ℋ (X 4)) (hx : K.Bd (-0.8 * l) x) :
    K.Sym (c.x - l) 8500 (brushAmp c s A v n sign r) x

/-- One-atom laws at every print interaction. -/
class BrushKit : Prop where
  law {c : Tint} {s : ℋ Spot} (hs : Spot.Ready c s)
      {A : ℋ (Bool → FlashAtom)} (ha : Ev (∀ b, s.atoms b = {A b}))
      {v : ℋ Low} (hv : Low.Good v) (n : ℋ ℤ) (sign : ℋ Bool) :
    BrushLaw c s A v n sign

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
