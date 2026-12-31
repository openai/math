module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Slot

/-! # Clear skies on the winding paths

The early wind remains the play itself through covered gates.
Agreements are global spatially; estimates for reference and
trial motions use them on the region of cavity clearance.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol

variable [Scale] [p : Params]

open LaunchDepth Cadence
open HarmonicTransfer.Return (fee)

variable [Base]

/-- Path-dependent ambient: during short launch use track play.
After the gate it is absolute again. -/
def Pack.shorter (x : Pack) (c : LaunchDepth.Track) (i : ℕ)
    (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  if t ≤ c.gate i then (Track.play c i).prog t else x.ambient t

/-- Play still active through this gate. -/
def EarlyPlay (c : LaunchDepth.Track) (k : ℕ) (x : Pack) : Prop :=
  EqOn x.ambient c.whole.prog (Track.path c 0 ∩ (Track.toGate c) k)

/-- Agreements on paths with earlier entries. -/
structure Forecast (c : LaunchDepth.Track) (k : ℕ) (x : Pack) : Prop where
  actual : EqOn (x.shorter c 0) x.ambient (Track.path c 0)
  suffix_eq {i} : i ≤ k → EqOn (x.shorter c i) x.ambient (Track.suffixBand c i)
  prog {i} : i ≤ k → EqOn (x.shorter c i) (Track.play c i).prog
    (Track.path c i ∩ (Track.toGate c) k)

variable [Return.Baseline]

/-- Region over times in I. -/
abbrev patch (I : Set 𝓡) := region ∩ Prod.fst ⁻¹' I

/-- Price on the early program. -/
abbrev clear := Real.exp (p.S 211)

/-- Placement, suffix agreements and estimates.
Until a held gate k (pin covers entry-0 through k), the short-path ambient
is still the play from every earlier entry; the branch switch does not
introduce a jump at its gate. The last estimate is easier on the program itself
and thus with wider margins. -/
structure Forecasts [BufferedCylinder.Day]
    [BufferedCylinder.Hall] (c : LaunchDepth.Track) : Prop where
  initial : EarlyPlay c c.m 0
  earlyPlay {x : Pack} {d : Dial} {k} :
    Pin d x → k ≤ c.m → (Track.path c) 0 ∩
      (Track.toGate c) k ⊆ d.pin → EarlyPlay c k x
  forecast {k x} : k ≤ c.m → EarlyPlay c k x → Forecast c k x
  fair {i k x} {d : Dial} (hd : d.OK) (cheap : Cheap d x)
      (hk : k ≤ c.m) (hx : EarlyPlay c k x) (hi : i ≤ k) :
    Fair d (patch (Track.path c i)) (x.shorter c i) (Return.fee 300)

  early {x : Pack} {I : Set 𝓡} {i} (io : IsOpen I) (sub : I ⊆ (Track.early t1))
      (eq : EqOn x.ambient (Pack.ambient 0) (Track.path c 0 ∩ I)) (hi : i ≤ c.m) :
    Temperate (patch (Track.path c i ∩ I)) (fun _ => clear⁻¹) 1 (x.shorter c i) clear

class Weather [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] : Prop where
  held {x : Pack} {d : Dial} (pin : Pin d x) :
    EqOn x.ambient (Pack.ambient 0) (d.pin ∩ Iio 1)
  one : Forecasts t1
  two : Forecasts t2

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
