module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Junction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind

/-!
# Spectrum and wavelength tests for the optical weld

We normalize the junction Hamiltonian **after** the high correction.
Like the vacuum part, it benefits from the through-calculation
width accounting. Here's the certificate needed on a tape:
a positive-depth width and axial localization test, and a spectral
and comoving width test through the belt. The belt tests here use
the rigorous solver chart ("rig"), not necessarily the glider chart
finally used for the optical normalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

/-- Depth extent of testing for the Hamiltonian probe. -/
def slab (p : Params) (r : Room) : Set X4 :=
  {X | 0.86 * p.front ≤ r.ann.level X ∧ r.ann.level X ≤ mon (p.fy (0.324 * p.w))}

/-- Localization of the nonaxisymmetric effects. -/
def pocket (p : Params) (r : Room) : Set X4 :=
  {X | Price (p.ny (-p.v 230.31)) ((r.ann.pitch X - r.pJ) / p.α)}

/-- Rig Penrose to Cartesian. -/
def rig (p : Params) (r : Room) (u : X4) : X4 :=
  r.φ (dil p.α u)

/-- Using a full-azimuthal-period Fourier test on the sky. -/
def sky (ν : K) (a : K × K) : D.Sky :=
  ![a.1 * (2*K.pi/ν), a.2 * (2*K.pi), 0]

/-- Optical tests on a field. The time frequency for the periodicity
is `ν`. -/
structure Tin (j : Ray.Junction) (r : Room) (ν : K) (f : D.Sky × X4 → KC) : Prop where
  width (X) : X ∈ slab j.toParams r →
    Hol (fun Z => f (0,Z)) (disc (j.fy (c 75)) X)
  axis (X) : X ∈ slab j.toParams r → X ∉ pocket j.toParams r →
    ∀ z, f (![0,z,0],X) = f (0,X)
  lens (d : K) (u : X4) : Price (j.ny (-j.v 230.36)) d → Price 0 (u 2) →
    Hol (fun y => f (0,rig j.toParams r (j.site d y))) (disc (j.ny 1) u)
  spectrum (u : X4) : Price (j.ny (-j.v 230.35)) (u 2) →
    ∀ k, CartInt k →
      fourierCoeffZ (fun a => f (sky ν a,rig j.toParams r u)) k ≠ 0 →
      j.Allowed u (k.1 * ν, k.2)

/-- A ledger witnessing the through-calculation optical precision. -/
def Fitting (j : Ray.Junction) (r : Room) (ν : K) {s : D.Studio} (w : D.Wind s) : Prop :=
  ∃ b : D.Ledger,
    b.Owns w D.still (j.m.v 241.29) ∧
    ∀ f, b (D.tick (j.m.v 241.29)) f → Tin j r ν (f ())

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye
