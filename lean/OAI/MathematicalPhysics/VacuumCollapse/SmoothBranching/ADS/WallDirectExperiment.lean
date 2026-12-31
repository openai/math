module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews

/-!
# AF seeds as tangent experiments

ADc1 and ADl. We use all waveform tests from the seed:
quiet past (all finite times), and future from any regular
window box, strictly before its top. Thus restricted windows
of existence suffice; regular future timelike infinity is
not needed.

In both cases we also use arbitrarily early *fixed* retarded
times, with the convention of zero news before the static
bend cut. The waveform convention is ⅔ times u-derivative of
the Bondi news, in cylinder frames, with u oriented away
from the seed (so increasing into the past on the past side).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ADS.Tangent

def Box.wave (b : Box) (p : Pol) : Waveform where
  pol := p
  dom := match p with
    | .past => Set.univ
    | .future => {q | q.1 < b.final q.2.1}
  signal := radiation b.news

def AFSeed.experiment (s : AFSeed) : Experiment where
  data := s.d
  waves := {w | (∃ b : Box, s.Quiet b ∧ w = b.wave .past) ∨
                (∃ b : Box, s.Test b ∧ w = b.wave .future)}

/-- Experiments from admissible AF seeds. -/
def Eligible : Set Experiment :=
  {E | ∃ s : AFSeed, s.Admissible ∧ E = s.experiment}

class AFValidAPI : Prop where
  valid : ∀ E ∈ Eligible, E.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
