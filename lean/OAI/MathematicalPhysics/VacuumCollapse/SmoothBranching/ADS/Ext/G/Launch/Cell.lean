module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Shade

/-!
# Cell coordinates

Reflecting proof, ADS chapter G. Profiles through an individual leg
are functions on events, over a thick leg domain (`rect`). They can
be packed and unpacked from rails.

* `space = true` gives physical event coordinates (disk chart); the
  pack follows a reference cone at fixed pulse parameter q.
* `space = false` gives label coordinates: q and birth direction,
  carried along the true rays. We still use radial angle as radial
  variable.

Phase conventions are for the stamp with phase base θ (at time zero).
Thus ordinary spacetime differentiation, in physical coordinates,
is used on the cell. The two legs of these cells are centered on
cones from near time zero; at the wall their times are near `+π/2`
for `σ = true`, `-π/2` for `σ = false`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen

variable [Request] [Design] [Block] [Loom] [Beacon] [Shade]

/-- Convert the stencil leg index to the echo convention. -/
def way (σ : Bool) : Echo.Rays.Dir :=
  bif σ then .plus else .minus

/-- Radial angle of a disk event. -/
def chi (x : KV 4) : K :=
  Pulse.angle (2 * krad (ksp x))

def rayUnit (x : KV 4) : KS2 :=
  KSph.toSph (ksp x)

/-- Directional leg chart. -/
def pack (σ space : Bool) (z : Dial) (q : K) (θ : Phase) (χ : K) (n : KS2) : KV 4 :=
  let t := bif space
           then (Shade.front z).face (way σ) θ χ n + Pulse.pitch * q
           else q
  ktx t ((Pulse.rho χ / 2) • n.val)

/-- Pulse parameter in a leg chart. -/
def off (σ space : Bool) (z : Dial) (θ : Phase) (x : KV 4) : K :=
  bif space
  then (x 0 - (Shade.front z).face (way σ) θ (chi x) (rayUnit x)) / Pulse.pitch
  else x 0

/-- Thick leg domain. -/
def rect (σ space : Bool) (z : Dial) : Set (Phase × KV 4) :=
  {a | chi a.2 ∈ Pulse.lane Beacon.pilot.width ∧ Price 0 (off σ space z a.1 a.2)}

/-- Rail restriction. -/
def stow (σ space : Bool) (z : Dial) {A : Type}
    (f : Phase → KV 4 → A) : Pulse.Rail A :=
  fun q θ χ n => f θ (pack σ space z q θ χ n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
