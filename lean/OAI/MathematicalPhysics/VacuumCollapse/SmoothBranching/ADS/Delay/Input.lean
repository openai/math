module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Hypotheses for the optical delay identity

We use real metrics (correspondingly, a single complex oscillator state).
Taylor-expand a pencil of compact metrics at empty AdS, with one-periodic
coefficients in units of 2π, through second order:

```
bg + ε g + ε² h.
```

These tensors are smooth up to the wall, normalizable there (we phrase the
boundary condition in terms of FG jets). The pencil solves vacuum through
order two. Finally the linear Weyl field, in the conventions
of `WBase.Weyl` and `WBase.TT`, is specified by the oscillator state.

These are our only assumptions. In particular no gauge condition is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Real Matrix

/-- Periodic normalizable compact perturbation on the disk. -/
structure Normal (g : Rep) : Prop where
  smooth : ∀ x ∈ tube, Cal.niceM g x
  symm : ∀ x ∈ tube, (g x).IsSymm
  per : ∀ x ∈ tube, g (x + tx (2 * π) 0) = g x
  quiet : ∀ (t : ℝ) (w : V 3), w ⬝ᵥ w = 1 → FG.Quiet g t w

/-- Rescaled Weyl field on the cylinder from a single oscillator. -/
def color (a : GravOsc) (p : ESU) : WCart.R4 ℝ :=
  WCart.pack ((Grav.polar a a p).map Complex.re) (-((Grav.polar a a p).map Complex.im))

/-- Delay hypotheses: the vacuum equations through second order,
with linear Weyl prescribed. -/
structure Input (a : GravOsc) (g h : Rep) : Prop where
  state : Grav.State a
  fst : Normal g
  snd : Normal h
  one : ∀ x, 0 < defZ x → WAction.dN defZ bg g x = 0
  two : ∀ x, 0 < defZ x →
    WAction.d2N defZ bg g g x + (2 : ℝ) • WAction.dN defZ bg h x = 0
  wave : ∀ x, 0 < defZ x →
    Ext.EE.Spot.linWeyl bg g x = defZ x • WCart.disk x (color a (ESU.stereo.symm x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay
