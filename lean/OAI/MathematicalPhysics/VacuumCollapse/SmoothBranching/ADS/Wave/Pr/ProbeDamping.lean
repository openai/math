module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeTideDetail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.FreqLaws

/-!
# Damping comparison

Connection of the tidal operator to geometric readings; reflecting
proof, ADS.

`PulseGood` sets the pulse scaling. For the electric test we require
that the packet is at high energy even on the bandwidth scale of
the test. Its tidal contribution, probed in pulse coordinates and
rescaled, is measured to high accuracy by our operator. Similarly
for the contribution to precession.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack Screen Matrix

class Damping [Tide] : Prop where
  damp_tide [Zoom] {U p u x r χ} (w : Waterline) (q : K) :
    PulseGood U p u x → 0 ≤ r → Tide.Test r χ →
    (∀ z, x z ≠ 0 → High r (erg z)⁻¹) → Price (-p) χ →
      Price (eGain*U/2) ((kip2 x (Tide.op χ x)).re -
        ∫ᶻ t, Spectrum.dot (χ t) (shrinkSpectrum u (w.tide q u x (q + u*t))))

  damp_spin [Zoom] {U p u x v} : PulseGood U p u x → Price 0 v →
    Price (eGain*U) ((kip2 x (Tide.spin v x)).re - v ⬝ᵥ (u • pp u x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
