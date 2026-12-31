module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportDesign
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Attested
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.ProtocolLaw

/-!
# Programming ordinary populations

Maps from engine grating data to densities on ordinary stripes, for
presentation by charging (Paper II A6/A14). The law of these programs,
including their explicit formula, is packaged as `ScoreSpec`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField
open scoped FastPack

/-!
## Ordinary density formula

The ordinary-stripe programs of Paper II A6/A14, before including the
tiny floors. `SeedWidth.data` is a common reference across several phases of
the construction. In slot charging its phase argument is taken periodically
(choose a representative centered at 0). In focusing the phase argument
lives on the full line; the profile incorporates both the background stripe
and the specific gratings.

* Units: terminal coordinates; density with pitch factored out.
* `y`: virtual cell index, `q`: strip coordinate, `A`: incoming axial label.
* `i`: packet label (charge).
-/

namespace SeedWidth
open AxisymmetricTransport

variable [Scale]

/-- The Bed shutter, as for the extended problem. -/
def curtain (b : Block) (s : Strip) (q A : 𝓡) : 𝓡 :=
  @AxisymmetricTransport.window _ ⟨.wide⟩ b s q A

/-- Ordinary reference density before grating. -/
def base [KPop] [DPop] [PadPop] (b : Block) (s : Strip) (y q A : 𝓡) : 𝓡 :=
  filmPop b s y q * curtain b s q A

/-- Grating addition. -/
def ping [GratingSpectrum] (gr : Skt) (b : Block) (s : Strip) (q A : 𝓡) (i : Label) : 𝓒 :=
  if b = .core ∧ s = .rc then
    wave (Label.ω i * (A / q)) * spectra gr i (-(A / q), q)
  else 0

open Classical in
/-- Reference density, as a function of incoming coordinates. -/
def data [KPop] [DPop] [PadPop] [GratingSpectrum]
    (gr : Skt) (b : Block) (s : Strip) (y q A : 𝓡) (i : Label) : 𝓒 :=
  (if i = 0 then (base b s y q A : 𝓒) else 0)
    + ping gr b s q A i

end SeedWidth

/-! ## In charging units -/

namespace LayerCharging
open Slot

variable [Scale] [Params] [FarApart]

/-- Incoming axial label at angle α. -/
def Dial.axial (d : Dial) (q α : 𝓡) : 𝓡 :=
  cbar d.period (d.chi q α) / rStar

/-- The programs. See `ScoreSpec` (only constraining programs on
the domain of wide-attested gratings). -/
class Score where
  /-- Ordinary population (excess over tiny floor, before calibration).
  Pitch factored out. Slot units. -/
  ordinary : Skt → Chorus
  /-- Its angular mean; doesn't depend on the grating. -/
  trunk : Chorus

export Score (ordinary trunk)

/-- Nonphysical trials can greatly amplify the angular part. -/
def fortissimo [Score] (g : Skt) (a : 𝓡) : Chorus :=
  trunk + a • (ordinary g - trunk)

variable [Capacity] [MovingLoop] [Choir] [Layout] [KPop] [DPop] [PadPop] [GratingSpectrum] [Score]

/-- Ordinary stripe program at the seam.

The reference density in slot units is formed by taking the incoming
coordinates specified by the angle (a periodic pulse). We give the
formula and several pointwise and packet bounds to ease its use both
for charging and for reading off subsequent focused data.

Firmness and relative stability are required at programs sufficiently
close to narrow ones. -/
class ScoreSpec : Prop where
  rig : RigOn ordinary {gr | Attested .wide gr}
  ordinary_tail {gr} (hg : Attested .wide gr) (b) (hb : Block.reserve ≤ b) (s) :
    ordinary gr b s = 0
  ordinary_eq {gr} (h : Attested .wide gr) (b s i) {x} (hx : x ∈ plain.dom) (α) :
    ordinary gr b s i (x, α) =
      (rStar : 𝓒) ^ 2 * SeedWidth.data gr b s x.1.2 x.2 ((dial b s).axial x.2 α) i
  at_bound {gr} (h : Attested .wide gr) (b s) {x} (hx : x ∈ plain.dom) :
    (dial b s).At (ordinary gr b s) x (‖rStar‖ ^ 2 * ‖L0‖)
  support {gr} (h : Attested .wide gr) {b s i α x} (hx : x ∈ plain.dom)
      (hn : ordinary gr b s i (x, α) ≠ 0) :
    x.2 ∈ Itin.stripe b s ∧ ‖(dial b s).axial x.2 α‖ ≤ ‖L0‖
  trunk_ok (slow red b s) : Profile slow red b s (trunk b s)
  mean_eq {gr} (h : Attested .wide gr) (b s) :
    trunk b s = call ((dial b s).avg (ordinary gr b s))
  play {gr} (h : Attested .wide gr) (red b s) :
    Profile false red b s (ordinary gr b s)
  loud {gr} (h : Attested .wide gr) {a} (ha : ‖a‖ ≤ scalePowerNorm 20000) (red b s) :
    Profile false red b s (fortissimo gr a b s)
  firm {gr} (h : Attested .wide gr) (near : TouchesNarrow gr) (b s) :
    Firm (dial b s) (ordinary gr b s)
  relative {g g₀} (h : Attested .wide g) (ht : TouchesNarrow g)
      (h₀ : Attested .wide g₀) (ht₀ : TouchesNarrow g₀) (b s) :
    ClosePop (Real.exp (-0.002)) (ordinary g b s) (ordinary g₀ b s)

end LayerCharging
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
