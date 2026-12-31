module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Source
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Ruling

/-!
# The Laurent calculation: interface

The packet-level transformation at the heart of cubic correction. See
`gfast` (matched solutions and plane lemma); here a meromorphic extension
in the dilation variable gives access to the various orders of the
expansions, working just with the sample values at the chosen dilations.

The sampled response (`Source`) tests three leaf waves with prescribed
phases/polarizations. A weighted average of the soft Einstein output
splits exactly into

* a linearized Einstein tensor on a wall-supported compact variation
  (`G`, an averaged wall lift);
* one stress `τ` for each leg, with controlled divergence, a fixed
  dependence of a wall jet when changing one synthesis frequency,
  and prescribed screen block.

We work with compact variables (compact metric, compact Einstein
residual, stresses); the screen formula has a conformal factor squared
multiplying an Einstein expression in physical variables.

Here and in `Source`, "soft" refers to the fully hard-neutral contribution.
The clock triple also sums to zero. Output formulas are for oriented
(complex) coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK

variable [Zoom]

open scoped Matrix

/-- Stress in ruling coordinates, on the ray. -/
def panel {d : Day} (r : Ruling d) (τ : KV 4 → Sq 4 KC) (h : K) : Sq 4 KC :=
  let J := Tint.wash (r.J h)
  Jᵀ * τ (r.x h) * J

/-- Formula for a one-leg stress: the slots with neither index along
the wave covector in the chart. The Einstein screen expression uses
plane waves, with boundary conditions given by the slot polarization
(single) and zero slope (pair). -/
def Screen (d : Day) (r : Ruling d) (Z : K) (m : WSlot K) (τ : KV 4 → Sq 4 KC) : Prop :=
  let e := r.screenTilt m.tilt
  let k := m.wavenumber 1
  let a := KC.wave (m.launchPhase 1 (d.booth.u r.q) r.n)
  ∃ s p, Plane.Played r.thread Z e k (r.slotSlope m) s p ∧
    ∀ h ∈ Set.Ioc (0:K) Z,
      (∀ i, i ≠ 0 → panel r τ h 1 i = 0) ∧
      yy (panel r τ h) = h.sin ^ 2 • a • Plane.stress r.thread e k s p h

structure Gentle (d : Day) (m : WSlot K) (c : ℝ) (f : KV 4 → Sq 4 KC) : Prop where
  fringe : Fringe (Mesh.wall (pace (m.index + 1)) (d.booth.Ice d.ret)).pad c f
  tile : TilesOn d.booth.trueSpace (d.booth.Ice d.ret) f
  symm : ∀ x ∈ d.booth.Ice d.ret, (f x).IsSymm
  jet {x} : z x = 0 → ∀ n ≤ 3, iterZ n f x (fun _ => -dr x) = 0

structure Echo (d : Day) (m : WSlot K) (s : Bool) (c : ℝ)
    (τ : KV 4 → Sq 4 KC) : Prop extends Gentle d m c τ where
  zero : ∀ x ∈ d.booth.Ice d.ret, ¬ d.booth.Opal m.chord (1/2)
    ((d.fleet.pen (Tilt.snap m.ell)).q s x) → τ x = 0
  div_zero : ∀ x ∈ Yard, resDiv omega (Tint.wash d.g) τ x = 0
  div_price : ∀ x ∈ d.booth.Ice d.ret, Price (0.75 * d.k) (resDiv omega (Tint.wash d.g) τ x)
  screen {r : Ruling d} : r.OK → r.leg = s → r.tilt = Tilt.snap m.ell → r.chord = m.chord →
    ∀ Z ∈ Zs d, 0 < Z → Screen d r Z m τ

/-- Receipt for one interaction (clock triple implicit). -/
structure Receipt (d : Day) (m : WSlot K) (r : K → Probe.Triad) (c : ℝ)
    (G : KV 4 → Sq 4 KC) (τ : Bool → KV 4 → Sq 4 KC) : Prop where
  lift_gentle : Gentle d m (-0.0001 * d.k) G
  lift_zero : ∀ x ∈ d.booth.Ice d.ret, x ∉ Yard → G x = 0
  echo (s) : Echo d m s c (τ s)
  ein : ∀ x ∈ d.booth.Ice d.ret,
    (mon 1 • ∫ᶻ j, d.now.weight j • (r j).soft.E x ∂d.now.dilations) =
    WAction.dB omega (Tint.wash d.g) G x + ∑ s, τ s x
  optical : ∀ x ∈ d.booth.Reel d.ret,
    (mon 1 • ∫ᶻ j, d.now.weight j • (r j).soft.O x ∂d.now.dilations) = 0

/-- The interaction formula, with joint lifts and jet matching
between interactions differing only in wave-number. -/
structure Output (d : Day) (r : Index → K → Probe.Triad) (c : ℝ)
    (G : Index → KV 4 → Sq 4 KC) (τ : Bool → Index → KV 4 → Sq 4 KC) : Prop where
  receipt : ∀ u, Eligible d u → Receipt d u.1 (r u) c (G u) (τ · u)
  liftG : LiftsOn (Function.uncurry G) ({u | Eligible d u} ×ˢ d.booth.Ice d.ret)
  liftτ (s) : LiftsOn (Function.uncurry (τ s)) ({u | Eligible d u} ×ˢ d.booth.Ice d.ret)
  jet {u v} : Eligible d u → Eligible d v → Like u v → ∀ s x, z x = 0 →
    iterZ 4 (τ s u) x (fun _ => -dr x) = iterZ 4 (τ s v) x (fun _ => -dr x)

class Theory : Prop where
  output [Zoom] {d : Day} {χ r} :
    d.Sound → 10^200 ≤ d.k → Source d χ r →
    ∃ c G τ, Output d r c G τ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
