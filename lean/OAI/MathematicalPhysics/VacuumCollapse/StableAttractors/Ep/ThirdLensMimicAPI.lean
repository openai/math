module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensMatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensLensPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitWireOn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensLabDay

-- internal

/-!
# Transmission across each trial leg

Used before tuning the reading maps. Ideal metric `stationI`, actual
metric the smoothed uncut problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Single-leg estimates across trials, stable under negligible knob changes. -/
class TrialOptics [Epoch] : Prop where
  mimic {k : ℋ Knob} {p : ℋ Port} {i : ℋ ℕ} :
    Ev (‖k‖ ≤ 1) → Ev (board.IsWire p) → Ev (i < (txWire k.1 p).n) →
    Leg.Mimic ((txWire k.1 p).leg i) (ER.tensor (gUNiceOn k)) stationI
      (aperture (lensPrice p))
  stable {k k' : ℋ Knob} {p : ℋ Port} {i : ℋ ℕ} :
    Ev (‖k‖ ≤ 1) → Ev (‖k'‖ ≤ 1) → K.Negl (k - k') →
    Ev (board.IsWire p) → Ev (i < (txWire k.1 p).n) →
    Leg.Indistinguishable ((txWire k.1 p).leg i) ((txWire k'.1 p).leg i)
      (ER.tensor (gUNiceOn k)) (ER.tensor (gUNiceOn k')) (aperture (lensPrice p))

theorem trialOptics : Usually TrialOptics := /-impl-/
  Lens.labDay.mono fun _ =>
    ⟨fun h w i => Lens.Test.mimic ⟨h, w, i⟩ (Lens.inPlay _),
     fun h v d w i => Lens.Test.stability ⟨h, w, i⟩ v d (Lens.inPlay _)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
