module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseModes

/-!
# Optical and secular normalization (AdS Q)

We use oscillator states in the wall momentum representation. See `WBase.Modes`.
Pairings `⟨·,·⟩` on oscillator states in the documentation below mean the
ordinary sesquilinear L² pairing (`ip2`), conjugate-linear **first**.

A convention on interval lengths: the optical and quartic action normalizations
`qOpt` and `actualB` refer to a **half** cycle (time π). In particular for a
secular increment or delay over the full cycle (2π) there will be a factor of 2.

These data classes are kept separate from their specifications to facilitate
sharing the conventions. As with all interfaces in this proof, the choices to
be used are the canonical instances in the assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

class OptNorm where
  /-- Optical action constant for a half cycle; thus `c = 2 * qOpt` in
  Proposition 'Optical action' (AdS). -/
  qOpt : ℝ
  pos : 0 < qOpt

export OptNorm (qOpt)

class SecNorm where
  /-- Linear boundary work factor: if `Λ` drives a real linear solution
  with full cycle increment `Δ`, then `Im ⟨y,Δ⟩ = qDrive ∫ Λ : W(y)`.
  Here `Λ` is the angular trace-free perturbation of the wall metric,
  `W(y)` is the trace-free angular projection of the cubic FG coefficient
  of the **real** wave of amplitude y, and integral is wall volume over
  the period `2π` (not normalized). -/
  qDrive : ℝ
  ne : qDrive ≠ 0

  /-- Quartic form (half cycle). Oscillator L² action norm.
  First two arguments linear, last two conjugate linear. Thus the
  full-cycle cubic secular increment (Taylor coefficient) is
  `2i P(x)`, where `⟨y,P(x)⟩ = actualB x x y x`.

  This form already includes the chiral projection: it takes arbitrary
  rapid functions in the four slots, projecting each onto charge −4. -/
  actualB : GravOsc → GravOsc → GravOsc → GravOsc → ℂ

export SecNorm (qDrive actualB)

/-- Wave data for complex perturbations: first positive-frequency amplitude,
then negative-frequency amplitude. This convention makes the map to fields
ℂ-linear with the ordinary module structure on the pair. The negative-frequency
convention here is obtained by conjugating (pointwise, no coordinate changes);
thus `(x, star x)` is the real datum with positive-frequency amplitude x. -/
abbrev GravPair := GravOsc × GravOsc

namespace GravPair

structure State (p : GravPair) : Prop where
  pos : Grav.State p.1
  neg : Grav.State (star p.2)

/-- Conjugate of wave data. -/
def flip (p : GravPair) : GravPair := (star p.2, star p.1)

@[simp] theorem flip_flip (p : GravPair) : p.flip.flip = p := by
  simp [flip]

theorem State.flip {p : GravPair} (hp : p.State) : p.flip.State where
  pos := hp.neg
  neg := by simpa [GravPair.flip] using hp.pos

end GravPair

/-- Metric representative and correction maps. Use on wave data (`GravPair.State`).
All fields in compact disk components (`defZ² · physical metric` convention).
Multilinear symmetric `med*` are periodic parts, with derivative normalization,
i.e. the formal solution of amplitude `a*x` to cubic order is

`bg + a * med1 x + a²/2 * med2 x x + a³/6 * (med3 x x x + t/(2π) med1 (sec3 x x x))`.

In particular the full-cycle cubic secular increment is `sec3 x x x / 6`. -/
class SecMetric where
  med1 : GravPair → V 4 → CM 4
  med2 : GravPair → GravPair → V 4 → CM 4
  med3 : GravPair → GravPair → GravPair → V 4 → CM 4
  sec3 : GravPair → GravPair → GravPair → GravPair

export SecMetric (med1 med2 med3 sec3)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
