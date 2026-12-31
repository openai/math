module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensMimicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensViewing

-- internal

/-!
# Transmission estimates on the tuned wires

Single-leg estimates transferred to g0; long chain through actual
rays, given a matched center extension and phase plane at each cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Tuned legs, transfer from uncut optics, and relay with an input plan. -/
class TunedOptics [Epoch] : Prop where
  mimic {p : ℋ Port} {i : ℋ ℕ} :
    Ev (board.IsWire p) → Ev (i < (txWire tuned.1 p).n) →
    Leg.Mimic ((txWire tuned.1 p).leg i) (ER.tensor g0) stationI
      (aperture (lensPrice p))
  transfer {p : ℋ Port} {i : ℋ ℕ} :
    Ev (board.IsWire p) → Ev (i < (txWire tuned.1 p).n) →
    Leg.Indistinguishable ((txWire tuned.1 p).leg i) ((txWire tuned.1 p).leg i)
      (ER.tensor g0) (ER.tensor (gUNiceOn tuned)) (aperture (lensPrice p))
  chain {p : ℋ Port} {P : ℋ Wire.Plan} :
    Ev (board.IsWire p) →
    Wire.Matched (txWire tuned.1 p) (ER.tensor g0) stationI P →
    Wire.Chain (txWire tuned.1 p) (ER.tensor g0) P (aperture (lensPrice p))

theorem tunedOptics : Usually TunedOptics := /-impl-/
  Lens.Viewing.usually.mono fun _ =>
    ⟨fun w i => (Lens.Slot.mk w i).mimic,
     fun w i => (Lens.Slot.mk w i).transfer,
     fun w h => Lens.chain w h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
