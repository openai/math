module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.FreqGate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Optic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainBerth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineHubFreight

/-!
# Connection with the regular filling

This is the step relating center readings to the individual pulse
formulas (ADS isynth, tidal probe). The regular problem, without the small
body, suffices here.

In amplitude expansion:

* The first coefficient solves unforced linearized Einstein. Its Weyl
  field is known from the prescribed momentum.
* The second coefficient (subtracting the detuned background) solves a
  forced equation. We need its center spectrum and connection. We pass to
  a gauge adapted to the pulses; center neutrality ensures the first
  coefficient vanishes near the center, which also works in the new gauge
  by its construction there. One can then arrange the second coefficient
  unchanged near the center.
* Now apply the cone and pole formulas to this filling, averaging in phase.
  Only the diagonal contractions of the stress survive. Thus this step
  outputs a sum of pulse readings. These are preasymptotic as far as the
  individual cells are concerned: we have *not* switched to their flat
  formulas. For the connection there is also the screw term from detuning.
* The errors here are just from the amplitude expansion, with generous
  room for losses at cell scale.

See `PulseLaw` and `Waterline` for the subsequent passage to flat formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen

variable [Request] [Design] [Block] [Loom] [OptNorm]

def ppBank (v : Boat) : Fin 3 → K :=
  (2 * K.real qOpt)⁻¹ • ∫ᶻ i,
    (∫ᶻ a, pp (v.grid.u i) (v.x i a) ∂gridZ) ∂siteZ

def tideBank (w : Waterline) (v : Boat) (t : K) : Spectrum :=
  (2 * K.real qOpt)⁻¹ • ∫ᶻ i,
    (∫ᶻ a, w.tide (v.grid.q i) (v.grid.u i) (v.x i a) t ∂gridZ) ∂siteZ

variable [Tidy]

class Connector : Prop where
  pole {v : Boat} {c e p k b s} : v.Port c e p → v.Berth c e p k b s →
    Price (0.48 * lumen)
      (mon (-lumen) • centerConn (regular s v.actual v.target)
        - (ppBank v - K.pi⁻¹ • v.speed.Ω))

  view : ∃ w : Waterline, (∀ q u t, w.tide q u 0 t = 0) ∧
    ∀ {v : Boat} {c e p k b s}, v.Port c e p → v.Berth c e p k b s →
      ∀ t, Price (0.48 * lumen) (lamp (regular s v.actual v.target) t - tideBank w v t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
