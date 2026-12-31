module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.ConeSound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteDefs

/-!
# Propagation over the echo kernel

Interface used to control the scalar solver via its weak spatial identity.
For charge propagation we intentionally stop at `Hue`: the equation will
be used separately to restore widths in the core and rim.

See ADS qecho, cone propagation; and qpackwall, sine across a rephasing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave

/-- The comoving arcs we need to integrate the echo kernel.

The small extra angular motion allows changes of variables in that
integral; importantly we don't need to allow this in time or radius. -/
structure Trail [Zoom] (f : K → K → K) (b : K → KESU → KC) : Prop where
  price (t₀ : K) : ∃ p : ℝ, ∀ t ∈ delta, ∀ x ∈ KESU.half,
    Price 0 (x.1 - t₀) → Price p (b t x)
  arc (t₀ : K) (r : K) : r ∈ Set.Icc 0 (K.pi / 2) → ∀ n : K → KS2, Arc n →
    (∀ t ∈ delta, n t ∈ kBall 18 (n 0)) →
    Arc (fun t => b t (Box.turn (f t) (t₀, KS3.polar r (n t))))

class ConeTheory [Request] [Design] [Block] [Loom] : Prop where
  hue {bp bm vp vm} {P : Plan} {k ν} :
    Sound bp bm vp vm → P.Valid k → P.Paint ν bp → P.Paint ν bm →
    P.Hue ν vp ∧ P.Hue ν vm

  arc {f} {bp bm vp vm : K → KESU → KC} :
    (∀ t ∈ delta, Sound (bp t) (bm t) (vp t) (vm t)) →
    Box.StepArc f → Trail f bp → Trail f bm → ∀ x ∈ KESU.half,
    Arc (fun t => vp t (Box.turn (f t) x)) ∧ Arc (fun t => vm t (Box.turn (f t) x))

  price {bp bm vp vm} :
    Sound bp bm vp vm → ∀ {p : ℝ} {t : K},
    (∀ x ∈ KESU.half, x.1 ∈ Set.Icc (t - 2*K.pi) t →
      Price p (bp x) ∧ Price p (bm x)) → ∀ {q}, q ∈ KS3.half →
    Price p (vp (t,q)) ∧ Price p (vm (t,q))

namespace Sound
export ConeTheory (hue arc price)
end Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
